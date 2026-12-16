(** OpenAI (2026), Lemma 7.2. Sizes of the two linear maps *)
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
From OpenAI2026aer Require Import FailureGraphChange FailureRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureDistortion.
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

(** Source for [aer_failure_distortion]: blueprint ce:failed
    and eq:st:centre. The parameter change is contractive.
    Its inverse expands lengths by at most one per cent. *)
Lemma aer_failure_distortion (L : H) (P0 G0 : Hom (E m) (E m)) :
    ON m l L <= 1/100 ->
    @aer_inward_change R (E m) (N m) P0 G0 ->
    (forall v, N n (push L (P0 v)) = N m v) ->
    (forall v, N m (P0 v) <= N m v) /\
    (forall v, N m (G0 v) <= (101/100)* N m v).
Proof.
move=> small change iso.
have [hp [hq [_ [_ [pj [_ [pi _]]]]]]] := mk2_9_2_comparison_frame frame.
have ih := orthogonal_map_norm (IP m) (IP n) hp.
have iv := orthogonal_map_norm (IP l) (IP n) hq.
split=> v.
- have le := (menne_projection_contract (mk2_8_2_projections_menne frame) (push L (P0 v))).1.
  by rewrite iso hom_addE hom_compE (linD (hom_linear p)) pj pi addr0 in le.
have same := iso (G0 v); rewrite (aer_inward_inverse_cancel change) hom_addE hom_compE in same.
have le := inner_norm_triangle (IP n) (j v) (i (L v)).
rewrite same ih iv in le.
have price := le_trans (norm_operator_bound (op m l _) v)
  (ler_wpM2r (inner_norm_nonnegative (IP m) _) small).
by lra.
Qed.
End FailureDistortion.
