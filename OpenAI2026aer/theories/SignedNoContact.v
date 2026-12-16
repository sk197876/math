(** OpenAI (2026), Theorem 3.1. The consequence of packing. *)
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
  GaussianCutoff ExcessWitness ExcessRun ExcessPath
  FluxPlacement ContactCell ContactMeasure LocalisationBackground
  ExcessLocal ExcessParameters SignedExcessRates BandChoice TotalVariation MassVariation.
From Federer Require Import CompactMetricSubset TopologicalProductMaps
  RadonMeasureUP DaniellIntegralUP CompactSupportFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedNoContact.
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


Local Notation period := (16*1:R).
Local Notation cell := (@aer_contact_cube R m period).
Local Notation YY := [the metricType R of Y].
Local Notation ZZ := [the metricType R of (@metric_subset R YY cell)].
Local Notation inc := (fun z : ZZ => (val z : Y)).
Local Notation G := (@aer_contact_gaussian R m period).


Variables (curved : bool) (j q : nat) (k kappa Q0 : R).

(** Source for [aer_signed_no_contact]: blueprint pk:completion
    and eq:pk:all-contact-bound. For all sufficiently
    large levels there is no contact measure of the
    indicated size. The count q denotes the number
    of reference sheets. *)
Definition aer_signed_no_contact (t0 : R) :=
  forall (S U W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
    (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (rho : set Y -> \bar R) (p0 h : R) (y : Y) (l t : R)
    (Z : T -> ZV) (DZ : T -> Hom T ZV)
    (w : Y -> line) (h0 : set Y -> \bar R) (E0 : set Y),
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
  let f0 := aer_signed_rate q t in
  let r := @aer_excess_roof R t f0 in
  let eta := exp0 (-(2* f0)) in
  let Z1 := fun x => adj (Z (phi x)) in
  let F := fun v : bundle U => point S (pt (set_val v)) in
  let proj := fun w : bundle U -> R =>
    measure_pushforward F (measure_with_density V (real_total_integrand w)) in
  let coord := fun mu => measure_pushforward (phi : X -> Y)
    (measure_restrict mu (psi @` K)) in
  let tilt := coord (proj (aer_tube_tilt tube)) in
  let cost := coord (proj (@aer_tube_weight R n m S U Xi D curved)) in
  let nu := measure_pushforward (point S) (@local_varifold_weight R n m U V) in
  let total := @aer_contact_total R Y rho tilt cost in
  let unit := @aer_base_inverse R T y l in
  let push := fun mu => measure_pushforward (unit : Y -> Y) mu in
  let place := fun mu => @aer_contact_placed_measure R m 0 1 (l^+m)^-1 (push mu) in
  let action := @aer_contact_combination R ZZ
    (place (coord nu)) (place (coord Ha)) (place tilt) (place cost)
    (place tilt) q%:R Q0 0 in
  let tau := place total in
  let mu := @aer_flux_placed R m y l total in
  let bg := @aer_localisation_background R m period d ZZ inc tau in
  let source := fun (x : Y) (s : R) => action (fun z => G (x-inc z,s)) in
  (total (cb y (4* l)%R) <= (d* l^+m)%:E)%E ->
  0 < r <= 1 -> k* l <= 1 -> k* h <= 1/16 ->
  is_measure tilt -> is_measure cost ->
  is_measure tau -> is_radon_measure tau -> (tau setT <= d%:E)%E ->
  is_daniell_integral (@compactly_supported_continuous_functions R ZZ) action ->
  (exists variation, aer_total_variation action variation /\
    forall H0, (variation H0 <= (Q0+3)%:E * tau H0)%E) ->
  @aer_contact_finite_measure R YY h0 ->
  ((eta* d)%:E <= h0 E0)%E ->
  (forall x, E0 x -> exists s v,
    [ /\ @aer_excess_contact R m period mu (exp0 (-(f0^+2))) r w source eta bg x s v,
      mdist mid x <= 1, avg h0 (x,s) <= (Q0+3)* exp0 (-(f0^+2)) &
      forall z, s <= z <= 2* r -> avg mu (x,z) <= exp0 (-(f0^+2)) ]) ->
  False.
End SignedNoContact.
