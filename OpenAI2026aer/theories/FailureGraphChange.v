(** OpenAI (2026), Lemma 7.2. An isometry at the centre of the fitting disk *)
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
From Federer Require Import FiniteIndependence FiniteSpans OrthonormalFamilies OrthonormalisationUP
  OrthogonalBasisCriteria EuclideanStiefelInnerSplitting FrameImageSpan PositiveGramSchmidtUP
  PositiveGramSchmidt PositiveGramSchmidtSmooth EuclideanFrameAssemblySmooth.
From OpenAI2026aer Require Import GluedJet.
From MK2 Require Import ComparisonAdaptedProjections.
From Menne2012 Require Import ProjectionPairGeometry.
From Federer Require Import LipschitzUP TangentConeUP InnerNormInequalities.
From MK2 Require Import HeightNearestSecondOperator.
From OpenAI2026aer Require Import GluedSecondForm.
From Federer Require Import NormalConeUP InnerProductLaws.
From Federer Require Import ProductInnerDifferential.
From OpenAI2026aer Require Import InwardAffine InwardHigher FailureJetBounds FailureTaylor FailureSlope.
From OpenAI2026aer Require Import InwardTangent ChartCoordinates ContactInterior.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureGraphChange.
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
Local Notation B d := (@euclidean_inner_product R d).
Local Notation ad := (@euclidean_rectangular_adjoint R m l).
Local Notation push L := (j + hom_comp i L).
Local Notation Z := (Hom (E l) (E n)).
Variables (A : set (X m)) (f : E m -> E l) (L : E m -> H).
Local Notation g := (@aer_glued_graph R m l p q 0 f).
Local Notation S := (g @` A : set (X n)).
Local Notation hor := (fun z : X n => (p (z-0) : X m)).
Local Notation W := (hor @^-1` A).
Local Notation M := (fun x => push (L x)).
Local Notation change := (@aer_inward_change R (E m) (N m)).
Hypotheses (oa : open A) (cv : is_inner_convex A)
  (cf : norm_class (GN m) (GN l) A f 2%N)
  (df : forall x, A x -> has_norm_differential (N m) (N l) A f x (L x)).
Local Notation chart := (@aer_glued_graph_chart R m l T p q 0 frame f A 2 oa cf).
Local Notation high := (@aer_glued_graph_manifold R m l T p q 0 frame f A 2 oa cf isT cv).
Local Notation dg := (fun x ax => @aer_glued_graph_differential R m l p q 0 f A x (L x) (@df x ax)).

(** Source for [aer_failure_graph_change]: blueprint ce:failed
    and eq:st:centre. Express an orthonormal basis of the tangent
    plane at y in the original coordinates and use the slope
    bound to estimate both changes of parameter. *)
Theorem aer_failure_graph_change y :
    A y -> ON m l (L y) <= 1/8 ->
    (forall z, A z -> norm_tangent_cone (N n) S (g z) = range (M z)) /\
    exists P0 G0, change P0 G0 /\ forall v, N n (M y (P0 v)) = N m v.
Proof.
move=> ay small.
have [C dc] := (@norm_class_firstP R (E n) (E m) (N n) (N m) (GN n) (GN m)
  W hor).1 (norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart)).
have dif z (wz : W z) := norm_class_one_differential dc wz.
split.
- move=> z az.
  have [_ _ tan] := @aer_chart_tangent R m n S W A hor g chart C M dif dg z az.
  exact tan.
have [P0 [G0 [left right iso]]] :=
  @aer_inward_tangent_basis R m n S W A hor g chart C M dif dg high y ay.
have [hp [hq [_ [_ [pj [_ [pi _]]]]]]] := mk2_9_2_comparison_frame frame.
have ih := orthogonal_map_norm (IP m) (IP n) hp.
have iv := orthogonal_map_norm (IP l) (IP n) hq.
exists P0,G0; split=> //; constructor=> // v.
- have le := (menne_projection_contract (mk2_8_2_projections_menne frame) (M y (P0 v))).1.
  rewrite iso hom_addE hom_compE (linD (hom_linear p)) pj pi addr0 in le.
  by have := inner_norm_nonnegative (IP m) v; lra.
have same := iso (G0 v); rewrite right hom_addE hom_compE in same.
have le := inner_norm_triangle (IP n) (j v) (i (L y v)).
rewrite same ih iv in le.
have price := le_trans (norm_operator_bound (op m l _) v)
  (ler_wpM2r (inner_norm_nonnegative (IP m) _) small).
by have := inner_norm_nonnegative (IP m) v; lra.
Qed.

(** Source for [aer_failure_affine_reference]: blueprint ce:failed,
    eq:st:centre. The change in the differential is vertical.
    Estimate it in the new coordinates from the change of slope. *)
Theorem aer_failure_affine_reference y P0 G0 k :
    change P0 G0 -> (forall v, N n (M y (P0 v)) = N m v) -> 2 <= k ->
    let a := aer_inward_affine y P0 in
    let B0 := (a @^-1` A) in
    (forall x, B0 x -> ON m l (L (a x)-L (a 0)) <= N m x) ->
    @aer_contact_interior_reference R n m B0 (fun x => g (a x)) k.
Proof.
move=> ci iso big a B0 close.
have [_ [hq _]] := mk2_9_2_comparison_frame frame.
have iv := orthogonal_map_norm (IP l) (IP n) hq.
exists (hom_comp (M y) P0); split; first exact iso.
move=> x bx; exists (hom_comp (M (a x)) P0); split.
- exact (@aer_inward_preimage_differential R (E m) (E n) (N m) (N n)
    (GN m) (GN n) y P0 G0 ci A g x _ (dg _ bx)).
move=> u.
have eqn : a 0 = y by rewrite /a /aer_inward_affine (lin0 (hom_linear P0)) add0r.
have bd := close _ bx; rewrite eqn in bd.
have cancel0 (a1 a2 a3 : E n) : a1+a2-(a1+a3) = a2-a3.
  by rewrite opprD addrACA subrr add0r.
rewrite !hom_compE !hom_addE !hom_compE cancel0 -(linB (hom_linear i))
  -(linB (hom_eval_linear _)) iv.
apply: le_trans (norm_operator_bound (op m l _) _) _.
apply: le_trans (ler_wpM2r (inner_norm_nonnegative (IP m) _) bd) _.
apply: le_trans (ler_wpM2l (inner_norm_nonnegative (IP m) _) (aer_inward_stretch ci u)) _.
rewrite [N m x*(_*_)]mulrCA mulrA.
by apply: (ler_wpM2r (inner_norm_nonnegative (IP m) _));
  apply: (ler_wpM2r (inner_norm_nonnegative (IP m) _)); lra.
Qed.
End FailureGraphChange.
