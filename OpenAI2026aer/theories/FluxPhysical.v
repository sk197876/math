(** OpenAI (2026), Lemma 6.2. The cube estimate in physical coordinates. *)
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
  GaussianCutoff ExcessWitness ExcessRun FluxWindow FluxPlacement GridReverse.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxPhysical.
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

(** Source for [aer_flux_physical]: blueprint pk:reverse,
    eq:pk:cube-range through eq:pk:payment. The time t
    belongs to the interval on which the envelope I
    controls the Gaussian averages of the total error.
    Both heights and the curvature bound are physical. *)
Definition aer_flux_physical (curved : bool) (j q : nat)
    (k K1 L2 : R) (k0 : nat) (eps b0 : R) :=
  forall (S U W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
    (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (rho : set Y -> \bar R) (y : Y) (l : R)
    (Z : T -> ZV) (DZ : T -> Hom T ZV)
    (x : Y) (f : Y -> line) (a b T0 a0 F0 e t B1 : R) (A2 I : line -> line),
  aer_selection_tube k S Xi D curved V P ->
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  open W -> open A -> is_inner_convex A -> psi @` A = S ->
  compact K -> K `<=` A ->
  (forall z, A z -> k* NT z <= 1/6) ->
  norm_class GT GN A psi j -> cls A psi j k ->
  aer_contact_interior_reference A psi k ->
  is_norm_class_one_field NT oz A Z DZ ->
  (forall x, A x -> range (Z x) = inner_normal_cone N B S (psi x)) ->
  (forall x, A x -> forall v w, B (Z x v) (Z x w) = BZ v w) ->
  (forall x, A x -> forall u v,
    N (DZ x u v) <= k* NT u* NZ v) ->
  aer_chart_variation S V K phi psi q rho ->
  (forall z, (U `&` measure_support (@local_varifold_weight R n m U V)) z ->
    k* N (z-point S z) <= 1/16) ->
  0 < l -> l <= 1 -> k* l <= 1 -> cb y (4* l) `<=` K -> mdist mid x <= 1 ->
  0 < T0 -> log0 T0 <= F0 -> exp0 b <= 1 ->
  a <= t <= e -> b0 <= B1 -> B1 <= T0 -> B1 <= 2* t-log0 (I t) ->
  continuous f -> (forall z, 0 <= f z <= 1) -> (forall z, cb 0 2 z -> f z = 1) ->
  let Z1 := fun x => adj (Z (phi x)) in
  let F := fun v : bundle U => point S (pt (set_val v)) in
  let proj := fun w : bundle U -> R =>
    measure_pushforward F (measure_with_density V (real_total_integrand w)) in
  let coord := fun mu => measure_pushforward (phi : X -> Y)
    (measure_restrict mu (psi @` K)) in
  let tilt := coord (proj (aer_tube_tilt tube)) in
  let cost := coord (proj (@aer_tube_weight R n m S U Xi D curved)) in
  let total := @aer_contact_total R Y rho tilt cost in
  let mu := @aer_flux_placed R m y l total in
  let unit := @aer_base_inverse R T y l in
  let dil := @aer_base_dilation R T y l in
  let Q0 := (unit : Y -> Y) @` K in
  let centre := x-shift in
  let s := exp0 t in
  let level := 2* t-log0 (I t) in
  let d := exp0 (-level) in
  let L := pow B1 eps in
  let price := (l^+m)^-1 in
  let G := fun u => avg mu (x,u) in
  let W0 := fun u => exp0 u^+2* G (exp0 u) in
  (forall z, ~ Q0 z -> f z = 0) ->
  is_measure tilt -> is_measure cost -> @aer_contact_finite_measure R Y mu ->
  @aer_excess_run R a b T0 a0 K1 F0 L2 A2 W0 e I ->
  price* val0 (measure_pushforward (unit : Y -> Y) tilt)
    (aer_local_gaussian centre (2* s) f) <= G (2* s) ->
  @aer_excess_flux_witness R m n S U Q0 (fun z => unit (phi z))
    (fun z => psi (dil z)) k tube V d0 l centre s price f
    (aer_height_coordinates S Z1) (L^+2* d) (d/L) ->
  @aer_grid_reverse R m mu B1 eps k0 x (@aer_flux_window R L* s) level.
End FluxPhysical.
