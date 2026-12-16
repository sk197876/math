(** OpenAI (2026), Lemma 7.2. The margins of the signed patch *)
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
From Federer Require Import InnerCartesianContinuousMaps CurrentEuclideanLinearSmooth.
From Allard Require Import AllardProjectionContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureChartRoom.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation E := (R_n R m).
Local Notation N := (inner_norm IP).
Local Notation GN := (inner_norm_real_norm IP).
Variables (y : X) (ell : R) (P0 G0 : Hom E E).
Local Notation a := (@aer_inward_affine R E y P0).
Local Notation b := (@aer_inward_inverse R E y G0).
Local Notation A := (@metric_open_ball R X y (72* ell)).
Local Notation D := (a @^-1` A : set X).
Local Notation K := (@metric_closed_ball R X 0 (70* ell)).
Hypotheses (change : @aer_inward_change R E N P0 G0)
  (low : forall u, N (P0 u) <= N u)
  (high : forall u, N (G0 u) <= (101/100)* N u) (ep : 0 < ell).

(** Source for [aer_failure_parameter_open]: blueprint ce:failed.
    The transformed disk is an open convex ellipsoid. *)
Lemma aer_failure_parameter_open : open D /\ is_inner_convex D.
Proof.
split.
- have cont := @inner_bounded_linear_continuous R E E _ _ IP IP P0
    (@current_euclidean_linear_bounded R m m P0).
  have ca : continuous (fun z : X => (a z : X)).
    exact (@inner_metric_continuousD R [the topologicalType of X] E _ IP
      P0 (fun _ => y) cont (fun z => @cvg_cst _ y _ (nbhs z) _)).
  apply: (@open_comp X X a A); first by move=> z _; exact: ca.
  exact (@metric_open_ball_open R X y (72* ell)).
move=> u v hu hv t tn t1.
have eqn : a ((1-t) *: u + t *: v) = (1-t) *: a u + t *: a v.
  rewrite /aer_inward_affine (linD (hom_linear _)) !(linZ (hom_linear _))
    !scalerDr addrACA -scalerDl subrK scale1r.
  by [].
rewrite /D /preimage /= eqn.
exact (@aer_failure_ball_convex R m y (72* ell) _ _ hu hv t tn t1).
Qed.

(** Source for [aer_failure_parameter_room]: blueprint ce:failed.
    The support of the signed tests is taken in a compact
    subdisk in the new coordinates. *)
Theorem aer_failure_parameter_room :
    [ /\ D 0, K `<=` D,
      (forall x, D x -> N x < 73* ell) &
      forall z, N (z-y) <= 66* ell -> N (b z) <= 67* ell ].
Proof.
have pos := ep.
have sub : K `<=` D.
  move=> x; rewrite /K /D /preimage /A /metric_open_ball /metric_closed_ball /=
    (metric_sym (0:X)) (metric_sym y) !inner_metric_distanceE subr0 /aer_inward_affine addrK.
  by move=> sz; have := low x; lra.
split=> //.
- apply: sub; by rewrite /K /metric_closed_ball /= mdistxx; lra.
- move=> x; rewrite /D /preimage /A /metric_open_ball /= (metric_sym y)
    inner_metric_distanceE /aer_inward_affine addrK=> sz.
  by have h := high (P0 x); rewrite (aer_inward_cancel change) in h; lra.
move=> z sz; rewrite /aer_inward_inverse -(linB (hom_linear G0)).
by have := high (z-y); lra.
Qed.
End FailureChartRoom.
