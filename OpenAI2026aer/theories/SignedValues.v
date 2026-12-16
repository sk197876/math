(** OpenAI (2026), Theorem 3.1. The two terms of the corrected excess. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward MeasureRestriction
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  InwardSignedEstimate InwardHigher ChartVariation.
From Federer Require Import EuclideanRectangularAdjoint NormalConeUP InnerConvex CoveringFamilyUP.

From OpenAI2026aer Require Import InwardSignedCentre ContactInterior
  ContactCombination ContactFarHeight InwardSignedWeight NearHitRates
  SeparationGroups SeparationScale HeightCoordinates ConfigurationFibre.
From Federer Require Import MetricClosedBalls RealExponentialUP RealExponentialSealed
  RealPower.
From mathcomp Require Import finmap cardinality.

From Federer Require Import CompactSupportFunctionUP CompactSupportFunctionLattice
  MeasureBasic RadonMeasureUP RadonCompactScalarIntegral RealSubsetIntegralGraph
  MeasureSubsetIntegral RealExponentialLaws.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import RealMetricBackground StieltjesDistributionFunction.
From OpenAI2026aer Require Import BaseDilation ContactPlacement ContactWeight
  ContactGaussian ContactHeatKernel ContactBorelSource ContactTransfer
  SeparationCoordinateTransport SeparationActionTransfer TotalVariation MassVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedValues.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Local Notation Z0 := (R_n R (n-m)%N).
Local Notation hZ := (@euclidean_inner_productP R (n-m)%N).
Local Notation BZ := (@euclidean_inner_product R (n-m)%N).
Local Notation NZ := (inner_norm hZ).
Local Notation ZV := (Hom Z0 E).
Local Notation oz := (@euclidean_operator_norm R (n-m)%N n).
Local Notation gz := (@euclidean_operator_norm_is_norm R (n-m)%N n).
Local Notation adj := (@euclidean_rectangular_adjoint R (n-m)%N n).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation ob := (@metric_open_ball R Y).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation log0 := (@RealExponential.logarithm R).

Local Notation laws := (@RealExponential.laws R).
Local Notation val0 := (@radon_value R Y).
Local Notation measure := (set Y -> \bar R).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation act := (@aer_contact_combination R Y).
Local Notation total := (@aer_contact_total R Y).
Local Notation d0 := (n-m)%N.

Variables (S : set X) (K : set Y) (phi : E -> T) (psi : T -> E).
Local Notation patch := (psi @` K).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r patch)).
Local Notation back := (aer_chart_lift phi psi K).
Variables (nu mu P Q : set X -> \bar R).
Hypotheses (mn : is_measure nu) (mm : is_measure mu)
  (mp : is_measure P) (mq : is_measure Q)
  (pn : measure_measurable nu patch) (pm : measure_measurable mu patch)
  (pp : measure_measurable P patch) (pq : measure_measurable Q patch)
  (ps : patch `<=` S).
Variables (q C : R) (w : Y -> R).

(** Source for [aer_signed_values]: blueprint eq:st:ML.
    The reference integral is originally taken over S.
    The lifted test vanishes off the compact patch. *)
Theorem aer_signed_values (a b : R) :
  aer_corrected_excess S nu mu q P (back w) a -> int Q (back w) b ->
  act (coord nu) (coord mu) (coord P) (coord Q) (coord P) q C 0 w = a-C* b.
Proof.
move=> [z [d [[u [v [iu iv ->]]] id0 ->]]] ib.
have zero x (nx : ~ S x) : back w x = 0.
  by apply: aer_chart_lift_off; move=> px; exact (nx (@ps _ px)).
have ih := (@real_subset_integral_total R X mu S (back w) (back w) v%:E
  (fun _ _ => erefl) zero).1 iv.
by rewrite /aer_contact_combination (radon_valueP (aer_chart_lift_integral mn pn iu))
  (radon_valueP (aer_chart_lift_integral mm pm ih))
  (radon_valueP (aer_chart_lift_integral mp pp id0))
  (radon_valueP (aer_chart_lift_integral mq pq ib)) mul0r addr0.
Qed.
End SignedValues.
