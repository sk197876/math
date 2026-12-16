(** Menne (2010), proof of Lemma 3.11, p. 384. Pull back a
    variational test by the orthogonal alignment and apply the
    inverse rotation to its values. The test stays admissible,
    and the tangential divergence is preserved. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  Hom HomInner EuclideanRectangularAdjoint OrthogonalMaps HomeomorphismUP EquivariantPushforward
  FiniteCoordinates HilbertFormCompactness NormFiniteLinearBound NormOpenDomainLaws NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityOperations NormRegularityLinearMaps ProductInnerDifferential
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP PartialFunctionUP
  PartialFunctionPrecomposition PushforwardIntegral MeasureIntegralUniqueness.
From Allard Require Import AllardGrassmann AllardVarifolds AllardImageVarifoldUP AllardImageVarifoldMaps
  AllardImageVarifold AllardFirstVariation AllardFirstVariationFunctional AllardFirstVariationAffineAction.
From Menne2010 Require Import MultilayerOrthogonalPlanes MultilayerOrthogonalVarifold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerOrthogonalVariation.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Variable u : {linear E -> E}.
Local Notation L := (hom_of_linear u).
Local Notation L' := (euclidean_rectangular_adjoint L).
Local Notation v := (hom_as_linear L').
Local Notation F := (fun x : X => (u x : X)).
Local Notation DF := (fun _ : E => L).
Local Notation FG := (@image_bundle_map R n k u DF).
Local Notation image V := (@image_varifold R n k u DF V).
Local Notation div D := (@simplified_first_variation_integrand R n k D).
Hypothesis orthogonal_u : is_orthogonal_map dot dot u.

Lemma menne_3_11_orthogonal_test_pullback (G : set X) (g : E -> E) (Dg : E -> Hom E E) :
  first_variation_admissible G g Dg ->
  first_variation_admissible (F @^-1` G) (fun x => L' (g (u x)))
    (fun x => hom_comp L' (hom_comp (Dg (u x)) L)).
Proof.
move=> admissible.
have homeomorphism := @menne_3_11_orthogonal_homeomorphism R n u orthogonal_u.
have orthogonal_v := orthogonal_inverse orthogonal_u (homeomorphism_right_inverse homeomorphism).
have immersion := @menne_3_11_orthogonal_immersion R n u orthogonal_u.
have bounded (A : Hom E E) := @norm_finite_linear_bounded R E E N N hN hN n _ (@coordinate_basisP R n) A.
have smooth : norm_class_all_orders hN hN setT u.
  move=> j; exact: (@norm_class_linear R E E N N hN hN setT L j
    (fun x _ => norm_full_domain_interior N x) (bounded L)).
have differentiate x : has_norm_differential N N setT u x L :=
  @norm_class_one_differential R E E N N setT u DF (immersion_class_one immersion) x Logic.I.
pose g' x := g (u x).
pose Dg' x := hom_comp (Dg (u x)) L.
have [test_g' supported_g' unit_g'] := @first_variation_pullback_admissible R n u DF G g Dg
  smooth differentiate (homeomorphism_continuous homeomorphism) (immersion_proper immersion) admissible.
pose K := closure [set x : X | g' x <> (0:E)].
have norm_v x : N (L' x) = N x := orthogonal_map_norm IP IP orthogonal_v x.
split.
- apply: (@test_field_intro R n _ _ K).
  + move=> j; exact: (@norm_class_postcompose_linear R E E E N N N hN hN hN setT g' L' j
      (bounded L') (first_variation_test_smooth test_g' j)).
  + move=> x; exact: (@norm_differential_postcompose_linear R E E E N N N hN hN hN
      setT g' x (Dg' x) L' (bounded L') (test_field_differential test_g' x)).
  + exact: (test_field_support_compact test_g').
  + move=> x outside; change (L' (g' x) = 0).
    by rewrite (@test_field_zero_off_support R n g' x outside) linear0.
- apply: subset_trans _ supported_g'.
  apply: closureS=> x nonzero; move=> zero.
  change (g' x = (0:E)) in zero.
  apply: nonzero; change (v (g' x) = (0:E)).
  by rewrite zero linear0.
- by move=> x; rewrite norm_v; exact: unit_g'.
Qed.

Lemma menne_3_11_orthogonal_first_variation (V : set GB -> \bar R) (G : set X)
    (g : E -> E) (Dg : E -> Hom E E) :
  is_varifold V -> first_variation_admissible G g Dg ->
  first_variation (image V) Dg = first_variation V (fun x => hom_comp L' (hom_comp (Dg (u x)) L)).
Proof.
move=> is_V admissible.
have homeomorphism := @menne_3_11_orthogonal_homeomorphism R n u orthogonal_u.
have [test_g _ _] := admissible.
pose Dg' x := hom_comp L' (hom_comp (Dg (u x)) L).
have [test_g' _ _] := menne_3_11_orthogonal_test_pullback admissible.
have integrand z : div Dg (FG z) = div Dg' z.
  rewrite /simplified_first_variation_integrand /image_bundle_map /=.
  apply: (@menne_3_11_orthogonal_hilbert_pairing R n u orthogonal_u).
  - by move=> x; rewrite /Dg' !hom_compE hom_of_linearE (homeomorphism_right_inverse homeomorphism).
  - exact: (@menne_3_11_orthogonal_image_plane R n k u orthogonal_u z.2).
have input := first_variation_integral is_V test_g'.
have graph z a : partial_function_graph (real_total_integrand (div Dg')) z a <->
    partial_function_graph (partial_function_precompose FG (real_total_integrand (div Dg))) z a.
  change (partial_function_graph (real_total_integrand (div Dg')) z a <->
    partial_function_graph (real_total_integrand (fun w : GB => div Dg (FG w))) z a).
  by rewrite !real_total_integrand_graph integrand.
have pulled := measure_integral_graph_equivalent graph input.
have pushed := (measure_pushforward_integral_iff (varifold_measure is_V) pulled.1 _).1 pulled.
have immersion := @menne_3_11_orthogonal_immersion R n u orthogonal_u.
have output := first_variation_integral (allard_3_2_1_varifold is_V immersion) test_g.
rewrite (@menne_3_11_orthogonal_pushforward R n k u orthogonal_u V is_V) in output *.
exact: (EFin_inj (measure_integral_unique output pushed)).
Qed.

Theorem menne_3_11_orthogonal_open_variation (V : set GB -> \bar R) (G : set X) :
  is_varifold V -> open G ->
  (total_first_variation (image V) G <= total_first_variation V (F @^-1` G))%E.
Proof.
move=> is_V open_G.
have continuous_F := homeomorphism_continuous (@menne_3_11_orthogonal_homeomorphism R n u orthogonal_u).
have open_FG : open (F @^-1` G) := (continuousP _).1 continuous_F _ open_G.
rewrite (total_first_variation_open _ open_G) (total_first_variation_open _ open_FG).
apply: ge_ereal_sup=> _ [g [Dg [admissible ->]]].
rewrite (menne_3_11_orthogonal_first_variation is_V admissible).
apply: ereal_sup_ubound.
exists (fun x => L' (g (u x))), (fun x => hom_comp L' (hom_comp (Dg (u x)) L)); split=> //.
exact: (menne_3_11_orthogonal_test_pullback admissible).
Qed.

End MultilayerOrthogonalVariation.
