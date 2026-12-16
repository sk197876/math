(** OpenAI (2026), Proposition 4.3. Physical form of
    the estimate on a separated configuration. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationPhysical.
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
Local Notation c := (@aer_far_coefficient R).

(** Source for [aer_separation_physical]: blueprint
    ct:separated and eq:ct:separated-estimate. The scale l
    is that of the ball under consideration. The chart
    and the normal frame are inherited from a ball of
    scale p0. The heights and the test are physical. In
    the flat case the working radius is at most one. *)
Definition aer_separation_physical (curved : bool) (j q : nat) (qp : (0 < q)%N)
    (k kappa P0 Cmaj delta C t0 : R) :=
  forall (S U W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
    (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (rho : set Y -> \bar R) (p0 h : R) (y : Y) (l t : R)
    (Z : T -> ZV) (DZ : T -> Hom T ZV)
    (a : 'I_q -> Z0) (label : 'I_q -> bool),
  @is_euclidean_submanifold R n m j S ->
  aer_selection_tube k S Xi D curved V P ->
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  open W -> open A -> is_inner_convex A -> psi @` A = S ->
  compact K -> K `<=` A -> K `<=` cb 0 (4* p0) ->
  (forall z, A z -> k*NT z <= 1/6) ->
  norm_class GT GN A psi j -> cls A psi j k ->
  aer_contact_interior_reference A psi k ->
  norm_class GT gz A Z (j-2)%N -> is_norm_class_one_field NT oz A Z DZ ->
  (forall x, A x -> range (Z x) = inner_normal_cone N B S (psi x)) ->
  (forall x, A x -> forall v w, B (Z x v) (Z x w) = BZ v w) ->
  (forall x, A x -> forall u v,
    N (DZ x u v) <= k*NT u*NZ v /\
    NZ (adj (Z x) (DZ x u v)) <= k^+2*NT x*NT u*NZ v) ->
  aer_chart_variation S V K phi psi q rho ->
  0 <= h ->
  (forall x, U x -> measure_support (@local_varifold_weight R n m U V) x ->
    N (x-point S x) <= h) ->
  0 < l -> l <= 1 -> l <= p0 -> cb y (4* l) `<=` K -> t0 <= t ->
  ((curved = false /\ k=0) \/ p0+h <= exp0 (-(kappa*t))) ->
  let d := exp0 (-t) in
  let b := aer_separation_scale q.-1 t in
  let r := l*(exp0 (6*b)*Num.sqrt d) in
  let Z1 := fun x => adj (Z (phi x)) in
  let F := fun v : bundle U => point S (pt (set_val v)) in
  let proj := fun w : bundle U -> R =>
    measure_pushforward F (measure_with_density V (real_total_integrand w)) in
  let nu := measure_pushforward (point S) (@local_varifold_weight R n m U V) in
  let coord := fun mu => measure_pushforward (phi : X -> Y)
    (measure_restrict mu (psi @` K)) in
  let tilt := coord (proj (aer_tube_tilt tube)) in
  let cost := coord (proj (@aer_tube_weight R n m S U Xi D curved)) in
  let far := @aer_contact_far_measure R n m k S U tube V K phi psi
    (n-m)%N Z1 q qp a r in
  let val0 := @aer_contact_total R Y rho tilt cost in
  (val0 (cb y (4* l)%R) <= (d* l^+m)%:E)%E ->
  aer_majority_configuration V (point S) P (aer_height_coordinates S Z1)
    Ha (psi @` ob y (l/16)) a (Cmaj* l*Num.sqrt d) delta ->
  @aer_separated_groups R (n-m)%N q a label r ->
  forall w, @aer_inward_signed_weight R Y y l w ->
    @aer_contact_combination R Y (coord nu) (coord Ha) tilt cost far q%:R C
      (c t) w <= pow t (-P0)*d* l^+m.
End SeparationPhysical.
