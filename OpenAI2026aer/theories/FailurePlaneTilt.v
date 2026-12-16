(** OpenAI (2026), Lemma 7.2. Tilt of the tangent plane of the fit. *)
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
From OpenAI2026aer Require Import GluedJet FailureJetBounds.
From MK2 Require Import ComparisonAdaptedProjections.
From Menne2012 Require Import ProjectionPairGeometry.
From Federer Require Import LipschitzUP TangentConeUP InnerNormInequalities.
From Federer Require Import WhitneyNearestCenters InnerNearestUP NormalConeUP
  MetricLipschitzCompactImage.
From Federer1959 Require Import NearestPointDisplacements NearestPointContinuity NearestPointNormal.
From OpenAI2026aer Require Import ContactNearest GluedNearestPoint.
From Federer Require Import InnerProductUP InnerProductLaws TensorUP.
From Allard Require Import AllardOrthogonalProjectors AllardFiniteTangentProjector.
From OpenAI2026aer Require Import RadialProjection TiltBlock ShapeTrace.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailurePlaneTilt.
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

Variables (D : set (X n)) (x : X n) (L : H) (C : R).
Local Notation Z := (j + hom_comp i L).
Local Notation B := (@euclidean_inner_product R n).
Local Notation proj := (set_val T : Hom (E n) (E n)).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 D)
  (at0 : D x) (tangent : norm_tangent_cone (N n) D x = range Z)
  (cn : 0 <= C) (bound : ON m l L <= C).

(** Source for [aer_failure_plane_vertical]: blueprint ce:failed,
    eq:ce:charge. On the tangent plane the vertical coordinate
    is the slope applied to the horizontal coordinate. *)
Lemma aer_failure_plane_vertical v :
    norm_tangent_cone (N n) D x v -> N n v = 1 ->
    N n (v-proj v) <= C.
Proof.
move=> tv unit.
have [hp [hq [orth [dc [pj [qi [pi0 [qj plane]]]]]]]] := mk2_9_2_comparison_frame frame.
have eqn : v-proj v = i (q v).
  by rewrite plane hom_compE [Y0 in Y0 - _ = _](dc v) [j _+i _]addrC addrK.
have value : q v = L (p v).
  move: tv; rewrite tangent=> [[u _ <-]].
  have left : q (Z u) = L u by rewrite hom_addE hom_compE (linD (hom_linear q)) qj qi add0r.
  have right : p (Z u) = u by rewrite hom_addE hom_compE (linD (hom_linear p)) pj pi0 addr0.
  by rewrite left right.
rewrite eqn (orthogonal_map_norm (IP l) (IP n) hq) value.
have le := (menne_projection_contract (mk2_8_2_projections_menne frame) v).1.
rewrite unit in le.
exact (le_trans (norm_operator_bound (op m l L) (p v))
  (le_trans (ler_wpM2r (inner_norm_nonnegative (IP m) _) bound) (ler_piMr cn le))).
Qed.

(** Source for [aer_failure_plane_tilt]: blueprint ce:failed,
    eq:ce:charge. Sum the diagonal estimates on an orthonormal
    basis of the tangent plane. *)
Theorem aer_failure_plane_tilt :
    aer_tilt T (aer_tangent_plane surface at0) <= m%:R* C^+2.
Proof.
have [u [_ fr _ tang unit]] := @aer_tangent_frame R n m D x surface at0.
have count : \sum_(a<m) C^+2 = m%:R* C^+2 by rewrite sumr_const card_ord mulr_natl.
rewrite aer_tilt_swap aer_tangent_planeE fr frame_projector_hom_inner -count.
apply: ler_sum=> a _.
rewrite aer_perpendicularE (bilBl (inner_bilinear (IP n))) -aer_tilt_formE
  /aer_tilt_form -(inner_norm_sqr (IP n)).
exact (lerXn2r 2 (inner_norm_nonnegative (IP n) _) cn
  (aer_failure_plane_vertical (tang a) (unit a))).
Qed.
End FailurePlaneTilt.
