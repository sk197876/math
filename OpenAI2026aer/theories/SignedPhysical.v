(** OpenAI (2026), Theorem 3.1. Estimate on a fixed chart. *)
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
  SeparationCoordinateTransport SeparationActionTransfer TotalVariation MassVariation SignedExcessRates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedPhysical.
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

(** Source for [aer_signed_physical]: blueprint eq:sx:signed:conclusion.
    Use the original frame and the physical height.
    The chart is restricted to the region on which
    the differential is close to an isometry. *)
Definition aer_signed_physical (curved : bool) (j q : nat)
    (k kappa Q0 t0 : R) :=
  forall (S U W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
    (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (rho : set Y -> \bar R) (p0 h : R) (y : Y) (l t : R)
    (Z : T -> ZV) (DZ : T -> Hom T ZV),
  @is_euclidean_submanifold R n m j S ->
  aer_selection_tube k S Xi D curved V P ->
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  open W -> open A -> is_inner_convex A -> psi @` A = S ->
  compact K -> K `<=` A -> K `<=` cb 0 (4* p0) ->
  (forall z, A z -> k* NT z <= 1/6) ->
  norm_class GT GN A psi j -> cls A psi j k ->
  aer_contact_interior_reference A psi k ->
  norm_class GT gz A Z (j-2)%N -> is_norm_class_one_field NT oz A Z DZ ->
  (forall x, A x -> range (Z x) = inner_normal_cone N B S (psi x)) ->
  (forall x, A x -> forall v w, B (Z x v) (Z x w) = BZ v w) ->
  (forall x, A x -> forall u v,
    N (DZ x u v) <= k* NT u* NZ v /\
    NZ (adj (Z x) (DZ x u v)) <= k^+2* NT x* NT u* NZ v) ->
  aer_chart_variation S V K phi psi q rho ->
  0 <= h ->
  (forall x, U x -> measure_support (@local_varifold_weight R n m U V) x ->
    N (x-point S x) <= h) ->
  0 < l -> l <= 1 -> l <= p0 -> cb y (4* l) `<=` K -> t0 <= t ->
  ((curved = false /\ k=0) \/ p0+h <= exp0 (-(kappa* t))) ->
  let d := exp0 (-t) in
  let F := fun v : bundle U => point S (pt (set_val v)) in
  let proj := fun w : bundle U -> R =>
    measure_pushforward F (measure_with_density V (real_total_integrand w)) in
  let tilt := proj (aer_tube_tilt tube) in
  let cost := proj (@aer_tube_weight R n m S U Xi D curved) in
  let nu := measure_pushforward (point S) (@local_varifold_weight R n m U V) in
  let patch := psi @` cb y (4* l) in
  let back := aer_chart_lift phi psi K in
  (rho (cb y (4* l)%R) + (tilt patch + cost patch) <= (d* l^+m)%:E)%E ->
  forall w a b, @aer_inward_signed_weight R Y y l w ->
    aer_corrected_excess S nu Ha q%:R tilt (back w) a ->
    int cost (back w) b ->
    a-Q0* b <= exp0 (-aer_signed_rate q t)* d* l^+m.
End SignedPhysical.
