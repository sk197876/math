(** OpenAI (2026), Lemma 7.2. Bounds in a neighbourhood of the origin *)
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
From OpenAI2026aer Require Import GluedSecondForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureMapControl.
Variables (R : realType) (P Y : lmodType R).
Variables (NP : P -> R) (OY : Y -> R).
Hypotheses (GP : is_real_norm NP) (GY : is_real_norm OY).
Variables (d : nat) (b : 'I_d -> P) (hb : is_basis b).
Variable II : P -> Y.
Hypothesis smooth : norm_class GP GY setT II 2%N.

(** Source for [aer_failure_map_control]: blueprint ce:failed,
    eq:ce:physicalparameters. Use a single bound for the
    values and the derivative on a ball about the origin. *)
Lemma aer_failure_map_control :
    exists r k, [ /\ 0 < r, 1 <= k &
    forall z, NP z < r -> OY (II z) <= k /\
      exists B, has_norm_differential NP OY setT II z B /\
        forall v, OY (B v) <= k* NP v ].
Proof.
have [D [C [s [cp sp diff bound near]]]] :=
  @aer_glued_operator_control R P Y NP OY GP GY d b hb II 0
    smooth.
pose k := 1+OY (II 0)+C.
have nn := real_seminorm_nonnegative GY.1 (II 0).
have k1 : 1 <= k by rewrite /k; lra.
exists (Num.min 1 s),k; split=> //; first by rewrite lt_min ltr01.
move=> z; rewrite lt_min=> /andP[z1 zs].
have small : NP (z-0) < s by rewrite subr0.
split.
- have low : NP (0-0) < s by rewrite subrr (real_seminorm_zero GP.1).
  have le := (near _ _ small low).1.
  rewrite subr0 in le.
  have bd := le_trans le (ler_wpM2l (ltW cp) (ltW z1)).
  have tri := real_seminorm_triangle GY.1 (II z-II 0) (II 0).
  by rewrite subrK in tri; rewrite /k; rewrite mulr1 in bd; lra.
exists (D z); split; first exact (diff z).
move=> v.
have op0 := @aer_glued_operator_laws R P Y NP OY GP GY d b hb (D z).
have ck : C <= k by rewrite /k; lra.
exact (le_trans (norm_operator_bound op0 v)
  (ler_wpM2r (real_seminorm_nonnegative GP.1 _) (le_trans (bound _ small) ck))).
Qed.
End FailureMapControl.
