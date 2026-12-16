(** OpenAI (2026), Section 5. Traversal of a band. *)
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

From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import RealMetricBackground StieltjesDistributionFunction.
From OpenAI2026aer Require Import BaseDilation ContactPlacement ContactWeight
  ContactGaussian ContactHeatKernel ContactBorelSource ContactTransfer
  GaussianCutoff ExcessWitness ExcessRun ExcessPath.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessOutput.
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
Local Notation mid := (@aer_contact_midpoint R m (16*1)).
Local Notation shift := (@aer_contact_displacement R m 0 1).
Local Notation avg := (@aer_contact_average R m (@aer_contact_gaussian R m (16*1))).
Local Notation val0 := (@radon_value R Y).
Local Notation d0 := (n-m)%N.

Variables (S U : set X) (K : set Y) (phi : E -> T) (psi : T -> E)
  (k : R) (tube : @aer_nearest_tube R n m S U k)
  (V : set (bundle U) -> \bar R) (g : E -> Z0)
  (y : Y) (l : R) (tilt mu : set Y -> \bar R)
  (x : Y) (v b T0 F0 B1 eps C C0 c0 Q0 L2 : R).
Local Notation unit := (@aer_base_inverse R T y l).
Local Notation dil := (@aer_base_dilation R T y l).
Local Notation Q := ((unit : Y -> Y) @` K).
Local Notation centre := (x-shift).
Local Notation price := ((l^+m)^-1).
Local Notation L := (pow B1 eps).
Local Notation a := (log0 v).
Local Notation a0 := (F0^+2).
Local Notation G := (fun s => avg mu (x,s)).
Local Notation W0 := (fun t => exp0 t^+2* G (exp0 t)).
Local Notation level I := (fun t => 2*t-log0 (I t)).

(** Source for [aer_excess_output]: blueprint ex:bands and
    pk:reverse. Use physical normal coordinates for the
    multiplier and the unit chart for the Gaussian.
    The future estimates hold through the end e of the
    run, including the part after the traversal. *)
Definition aer_excess_output :=
  exists (multi : bool) (tb te e : R) (A I : line -> line)
    (Z dA dZ D Y0 H0 : R -> R) (f : Y -> line),
    te <= e /\ level I a <= B1/2 /\
    @aer_excess_run R a b T0 a0 10 F0 L2 A W0 e I /\
    @aer_excess_path R multi 20 a tb te a0 B1 10 C C0 c0 Q0
      (level I) I A Z dA dZ D Y0 H0 /\
    (multi = false -> forall t, tb <= t <= te -> H0 t = 0) /\
    continuous f /\ (forall z, 0 <= f z <= 1) /\
    (forall z, cb 0 2 z -> f z = 1) /\ (forall z, ~ Q z -> f z = 0) /\
    forall t, tb <= t <= te -> B1+1 < level I t < 2*B1-1 ->
    3*(I t/L) <= D t -> 10*H0 t <= D t ->
    let s := exp0 t in
    let d := exp0 (-level I t) in
    price* val0 (measure_pushforward (unit : Y -> Y) tilt)
      (aer_local_gaussian centre (2*s) f) <= G (2*s) /\
    @aer_excess_flux_witness R m n S U Q (fun z => unit (phi z))
      (fun z => psi (dil z)) k tube V d0 l centre s price f g (L^+2*d) (d/L).
End ExcessOutput.
