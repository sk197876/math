(** OpenAI (2026), Lemma 7.2. Uniform bounds on the second fundamental form *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.

From Federer Require Import InnerConvex SubmanifoldCoordinateParametrisation
  SubmanifoldParametrisationStraightening NormCoordinateTangent.
From Allard Require Import AllardFiniteTangentProjector.
From Federer Require Import EuclideanHomOperator EuclideanHomRegularity ContinuousOperatorUP
  NormOperatorNormUP HomSpaceNormTopology LinearBasis HomInner HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardProjectionFormula AllardProjectionSmooth.
From OpenAI2026aer Require Import GluedOperator GluedProduct GluedJetPair
  GluedJetSubstitution OperatorCalculus.
From Federer Require Import NormRegularityFiniteSum.
From OpenAI2026aer Require Import GluedProjection.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean.
From Federer Require Import NormDifferentialChain NormDifferentialDirectional
  CriticalRelativeDifferentialLaws RelativeClassUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From OpenAI2026aer Require Import GluedTangentProjection TangentRegularity
  TangentTensor TensorTrace MeanField.
From Federer Require Import NormDifferentialConvexBound NormDifferentialSubtraction
  InnerClosedBallConvex CoveringFamilyUP MetricClosedBalls.
From OpenAI2026aer Require Import GluedJet.
From MK2 Require Import ComparisonAdaptedProjections.
From Menne2012 Require Import ProjectionPairGeometry.
From Federer Require Import LipschitzUP TangentConeUP InnerNormInequalities.
From MK2 Require Import HeightNearestSecondOperator.
From OpenAI2026aer Require Import GluedSecondForm FailureFormJet FailureFormValue
  FailureFormControl FailureJetBounds TensorDerivative LiftCurvature GluedCurvature.
From MK2 Require Import ShapeOperatorContraction.
From Federer Require Import ProductInnerDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureGraphCurvature.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation H := (Hom (E m) (E l)).
Local Notation J := (Hom (E m) H).
Local Notation P := [the lmodType R of (H* J)%type].
Local Notation ON d s := (@euclidean_operator_norm R d s).
Local Notation GO d s := (@euclidean_operator_norm_is_norm R d s).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation he d := (@coordinate_basisP R d).
Local Notation e d := (@coordinate_basis R d).
Local Notation GH d s := (inner_norm_real_norm (@euclidean_hom_inner_productP R d s)).
Local Notation OJ := (@aer_glued_operator_norm R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation GJ := (@aer_glued_operator_metric R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation oj := (@aer_glued_operator_laws R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation NP := (@aer_glued_product_norm R H J (ON m l) OJ).
Local Notation GP := (@aer_glued_product_metric R H J (ON m l) OJ (GO m l) GJ).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation fields := (@aer_glued_fields R (E m) (E l) (N m) (N l) (GN m)
  (ON m l) OJ (GO m l) GJ).
Local Notation Q := (@aer_glued_projection R m l T p q frame).
Local Notation h z := (hom_comp p (Q z)).
Local Notation a z := (hom_comp (hom_of_linear (linear_id (E n))-Q z) i).
Local Notation V := (Hom (E n) (E n)).
Local Notation Y := (Hom (E n) V).
Local Notation OY := (@mk2_height_second_operator_norm R n).
Local Notation GY := (@mk2_height_second_operator_norm_is_norm R n).
Local Notation II := (@aer_failure_form_jet R m l T p q frame).
Local Notation sf := (@mk2_second_fundamental_form_norm R n).

(** Source for [aer_failure_graph_curvature]: blueprint ce:failed,
    eq:ce:physicalparameters. Extend the field from the graph
    by horizontal projection. Its differential on the tangent
    space agrees with that of any other extension. *)
Theorem aer_failure_graph_curvature :
    exists r k, [ /\ 0 < r, 1 <= k &
    forall (A : set (X m)) f L M D d C,
      open A -> is_inner_convex A -> (3 <= d)%N ->
      0 <= C -> 2* C < r -> jet A f d 1 C -> fields A f L M D ->
      let g := @aer_glued_graph R m l p q 0 f in
      let S := (g @` A : set (X n)) in
      forall Xi, @aer_reference_tensor R n m S Xi ->
      (forall y, S y -> forall b, @is_local_second_fundamental_form R n S y b ->
        (sf (norm_tangent_cone (N n) S y) b <= k%:E)%E) /\
      @aer_tensor_derivative_bound R n S k Xi ].
Proof.
have [r [k [rp k1 control]]] := @aer_failure_form_control R m l T p q frame.
exists (Num.min r 1),k; split=> //; first by rewrite lt_min rp ltr01.
move=> A f L M D d C oa convex d3 cn; rewrite lt_min=> /andP[cr c1] jf fld g S Xi tensor.
have cf := norm_class_lower (leq_trans (leqnSn 2) d3) jf.1.
have high := @aer_glued_graph_manifold R m l T p q 0 frame f A 2 oa cf isT convex.
have [_ _ df dm _] := fld.
have val := @aer_failure_form_value R m l T p q frame A f oa convex cf L M df dm Xi tensor.
have bd := @aer_failure_jet_bounds R (E m) (E l) (N m) (N l) (GN m) (GN l)
  (ON m l) OJ (GO m l) GJ (op m l) oj A f d C L M D d3 cn jf fld.
have kn := le_trans ler01 k1.
split.
- apply: (@aer_glued_form_bound R n m S Xi high tensor k kn).
  move=> _ [x ax <-].
  have [_ _ low _] := bd _ ax.
  by rewrite (val _ ax); exact (control _ (le_lt_trans low cr)).1.
move=> W Z y0 B [x ax <-] same db u tu v w.
have sx : S (g x) by exists x.
have [_ _ low cap] := bd _ ax.
have [_ [F [diff bnd]]] := control _ (le_lt_trans low cr).
have pair := (aer_glued_field_pair fld).2 x ax.
have both := norm_differential_chain (GN m) GP GY pair diff.
have [back _] := @aer_glued_graph_cancel R m l T p q 0 frame f.
have inv z : p (g z) = z by have h0 := back z; rewrite subr0 in h0.
have bp := @norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (GN n) (GN m)
  n (e n) (he n) p.
have dp := norm_differential_linear (GN n) (GN m)
  (norm_full_domain_interior (N n) (g x)) bp.
have both0 : has_norm_differential (N m) OY (fun z => A z /\ @setT P (L z,M z))
    (fun z => II (L z,M z)) (p (g x)) (hom_comp F (product_pair_hom (M x) (D x))).
  by rewrite inv.
have ext := norm_differential_chain (GN n) (GN m) GY dp both0.
have agree z (sz : S z) : Xi z = II (L (p z), M (p z)).
  by move: sz=> [a0 aa <-]; rewrite inv (val _ aa).
have eqn := @aer_relative_derivatives_agree R n S Y OY GY Xi W _ Z _ (g x) B _
  sx same (fun z sz _ => agree z sz) db ext u tu.
rewrite eqn; apply: le_trans (aer_glued_tensor_norm _ _ _) _.
apply: (ler_wpM2r (inner_norm_nonnegative (IP n) w)).
apply: (ler_wpM2r (inner_norm_nonnegative (IP n) v)).
rewrite !hom_compE; apply: le_trans (bnd _) _.
rewrite expr2 -mulrA; apply: (ler_wpM2l kn).
apply: le_trans (cap _) _.
exact (ler_pM (mulr_ge0 (ler0n R 2) cn) (inner_norm_nonnegative (IP m) _)
  (le_trans (ltW c1) k1) (menne_projection_contract (mk2_8_2_projections_menne frame) u).1).
Qed.
End FailureGraphCurvature.
