(** OpenAI (2026), Lemma 7.2. A finite dimensional operator field *)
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
From Federer Require Import FiniteDualDimension CoefficientCoordinates HomTensor
  NormRegularityFiniteSum NormFiniteLinearBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureAssembly.
Variables (R : realType) (X Y Z : lmodType R).
Variables (NZ : Z -> R) (NY : Y -> R) (NH : Hom X Y -> R).
Hypotheses (gz : is_real_norm NZ) (gy : is_real_norm NY) (gh : is_real_norm NH).
Variables (d h : nat) (e : 'I_d -> X) (b : 'I_h -> Y).
Hypotheses (he : is_basis e) (hb : is_basis b).

(** Source for [aer_failure_assembly]: blueprint ce:failed,
    eq:ce:physicalparameters. Use the covectors of a fixed
    basis to reassemble the field from its values. *)
Lemma aer_failure_assembly (F : Z -> Hom X Y) k :
    (forall x, norm_class gz gy setT (fun z => F z x) k) ->
    norm_class gz gh setT F k.
Proof.
move=> smooth.
pose c := dual_basis he.
have li a := (@hom_tensor_bilinear R X Y).2 a.
pose inj a := @HomMap R Y (Hom X Y) (@hom_tensor_pair R X Y a)
  (introT (asboolP _) (li a)).
have eqn : F = (fun z => \sum_(a<d) inj (c a) (F z (e a))).
  by apply: funext=> z; exact (finite_Hom_coefficients he (F z)).
rewrite eqn.
apply: (@norm_class_finite_sum R Z (Hom X Y) NZ NH gz gh setT
  [the finType of 'I_d] (fun a z => inj (c a) (F z (e a))) k).
- by move=> z _; exact (norm_full_domain_interior NZ z).
move=> a.
have bd := @norm_finite_linear_bounded R Y (Hom X Y) NY NH gy gh h b hb (inj (c a)).
exact (@norm_class_postcompose_linear R Z Y (Hom X Y) NZ NY NH gz gy gh
  setT (fun z => F z (e a)) (inj (c a)) k bd (smooth _)).
Qed.
End FailureAssembly.
