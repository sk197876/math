(** Allard (1972), proof of 4.12(1), p. 442.
    Apply the image-varifold integral formula to the integrand
    of the first variation. The chain rule contributes one
    factor of the dilation, which cancels one factor of its
    Jacobian. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal ereal topology normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric FiniteCoordinates Hom HomInner InnerProductUP Bilinear
  RealMetricBackground MeasureIntegralUP MeasureScaleIntegral
  MeasureUpperIntegralScale MeasureIntegralScaleLaw MeasureIntegralGraphEquivalence
  MeasureFiniteCharacteristicIntegral SummableRealFunctionUP InnerNorm
  NormRegularity NormRegularityOperations NormDifferentialUP NormDifferentialChain
  ProperMapUP HilbertFormCompactness.
From Allard Require Import AllardGrassmann AllardVarifolds AllardImageVarifoldMaps
  AllardImageVarifold AllardVarifoldScalings AllardFirstVariation
  AllardFirstVariationFunctional AllardWeakTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FirstVariationAffineAction.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation dvi := (@simplified_first_variation_integrand R n k).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation basis := (@coordinate_basisP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).

(** Source for [first_variation_pullback_admissible]: the pullback of
    each unit test field in the proof of Allard 4.12(1), p. 442.
    Its support lies in the preimage of the original compact support. *)
Lemma first_variation_pullback_admissible
    (F : E -> E) (DF : E -> Hom E E) (G : set X)
    (g : E -> E) (Dg : E -> Hom E E) :
  norm_class_all_orders hN hN setT F ->
  (forall x, has_norm_differential N N setT F x (DF x)) ->
  continuous (fun x : X => (F x : X)) ->
  is_proper_map (fun x : X => (F x : X)) ->
  first_variation_admissible G g Dg ->
  first_variation_admissible (F @^-1` G) (fun x => g (F x))
    (fun x => hom_comp (Dg (F x)) (DF x)).
Proof.
move=> smooth_F differential_F continuous_F proper_F [test_g support_g unit_g].
pose S := closure [set y : X | g y <> (0 : E)].
pose K : set X := F @^-1` S.
have dom : (fun x : E => setT x /\ setT (F x)) = setT.
  by apply/seteqP; split=> x _.
split.
- apply: (@test_field_intro R n _ _ K).
  + move=> j.
    have h := @norm_class_composition R E E E N N N hN hN hN
      setT setT F g j (smooth_F j) (first_variation_test_smooth test_g j).
    by rewrite dom in h.
  + move=> x.
    have h := @norm_differential_chain R E E E N N N hN hN hN
      setT setT F g x (DF x) (Dg (F x))
      (differential_F x) (test_field_differential test_g (F x)).
    by rewrite dom in h.
  + exact: (proper_F S (test_field_support_compact test_g)).
  + move=> x outside.
    exact (@test_field_zero_off_support R n g (F x) outside).
- apply: subset_trans _ (fun x hx => support_g (F x) hx).
  have closed_K : closed K.
    apply: (@preimage_closed _ _ (fun x : X => (F x : X)) S);
      last exact: closed_closure.
    by move=> x _; exact: continuous_F.
  change (closure [set x : X | g (F x) <> (0 : E)] `<=` K).
  rewrite ((closure_id K).1 closed_K).
  apply: closureS=> x hx.
  change (S (F x)).
  exact (@subset_closure [the topologicalType of X] [set y : X | g y <> (0 : E)]
    (F x) hx).
- by move=> x; exact: unit_g.
Qed.

(** Source for [first_variation_affine_action]: the calculation on each
    test field in Allard 4.12(1), p. 442. The map on the bundle sends
    (x, S) to (F x, S). The pulled-back field has the differential
    given by the chain rule, here stated explicitly. *)
Lemma first_variation_affine_action
    (V : set GB -> \bar R) (F : E -> E) (DF : E -> Hom E E)
    (b jac : R) (g gF : E -> E) (Dg DgF : E -> Hom E E) :
  is_varifold V -> is_proper_class_one_immersion F DF ->
  0 < b -> 0 < jac ->
  (forall z : GB, image_bundle_map F DF z = (F z.1, z.2)) ->
  (forall z : GB, image_bundle_jacobian DF z = jac) ->
  is_first_variation_test_field setT g Dg ->
  is_first_variation_test_field setT gF DgF ->
  (forall x, DgF x = b *: Dg (F x)) ->
  first_variation (image_varifold F DF V) Dg =
    (jac / b) * first_variation V DgF.
Proof.
move=> is_V immersion bp jp bundle_map bundle_jac test_g test_gF chain.
pose a := first_variation V DgF / b.
pose u z := dvi Dg (F z.1, z.2).
have integrand z : dvi DgF z = b * u z.
  by rewrite /u /simplified_first_variation_integrand chain
    (bilZl (inner_bilinear (hom_inner_productP ip ip basis))).
have test_integral := @first_variation_integral R n k V gF DgF is_V test_gF.
change (is_measure_integral V (real_total_integrand (dvi DgF))
  (first_variation V DgF)%:E) in test_integral.
have integral_scaled :
    is_measure_integral V (partial_extended_function_scale b
      (real_total_integrand u)) (b%:E * a%:E)%E.
  have val_e : (b%:E * a%:E = (first_variation V DgF)%:E)%E.
    rewrite -EFinM /a; congr (_%:E).
    by rewrite mulrCA mulfV ?gt_eqF // mulr1.
  rewrite val_e.
  apply: (measure_integral_graph_equivalent _ test_integral).
  move=> z y; rewrite real_total_scale_embedding_graph !real_total_integrand_graph.
  by rewrite integrand.
have source_integral :
    is_measure_integral V (real_total_integrand u) a%:E.
  have bn : b != 0 by rewrite (gt_eqF bp).
  have scale_iff := @measure_integral_nonzero_scale_iff R GB V
    (varifold_measure is_V) b (real_total_integrand u) a%:E bn.
  exact (proj1 scale_iff integral_scaled).
have alpha_continuous : continuous (dvi Dg : GB -> real_line_metric R).
  exact: (@first_variation_integrand_K R n k g Dg test_g).1.
have image_integral := (@image_varifold_affine_integral R n k F DF
  (fun x : X => (F x : X)) jac V (dvi Dg) a%:E
  is_V immersion jp bundle_map bundle_jac alpha_continuous).2 source_integral.
rewrite -EFinM in image_integral.
rewrite /first_variation (radon_valueP image_integral) /a /first_variation.
ring.
Qed.

End FirstVariationAffineAction.
