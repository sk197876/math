(** OpenAI (2026), proof of Proposition 4.3.
    The estimate required on the two separated restrictions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartRestriction InwardOpenSurface OpenTube TiltBlock ShapeTrace.
From Federer Require Import MeasureRestriction NormClassOneRestriction
  NormDifferentialLocal NormLinearDomainLaws NormBoundedLinearTopology
  NormMetric InnerNearestUP BorelRegularMeasureUP RadonMeasureUP.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import CoveringFamilyUP EuclideanBallVolume
  EuclideanLebesgueDimensions MeasureBasic NormDifferentialDirectional.
From OpenAI2026aer Require Import InwardScalarCells InwardSelection ChartVariation
  DilationChart DilationMetric DilationFamily DilationRoom SelectionBounds
  SelectionLaws DensityCount ContactGroupInteger.
From Federer Require Import InnerConvex RealExponentialUP RealExponentialSealed.
From OpenAI2026aer Require Import InwardSignedWeight InwardCellCharts
  ContactSignedCentre ContactShiftedEstimate ContactGroupVariation
  ChartPullback MassExcess SignedExcessRates.
From OpenAI2026aer Require Import ContactSmallRoom.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContactCellLaw.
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
Variables (k : R) (S : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T) (curved : bool) (j : nat).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation rate := (@aer_signed_rate R).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_contact_cell_law]: blueprint eq:ct:group-budget,
    eq:ct:child-parameter and eq:sx:signed:conclusion. The enlarged
    open ball carries the variation bound. The original weights
    are supported in the inner three quarters of the cell. *)
Definition aer_contact_cell_law (W : set X) (q : nat)
    (k1 kappa C t1 h zmax p0 : R) :=
  forall (U : set X) (tube : @aer_nearest_tube R n m S U k)
    (Xi : E -> J) (D : E -> H) (V : set (bundle U) -> \bar R) (P : E -> H),
  aer_selection_tube k S Xi D curved V P ->
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  compact Q -> Q `<=` A -> norm_class GT GO A M0 1%N ->
  (forall y, W y -> has_norm_differential N NT W phi y (C0 y)) ->
  (forall z, A z -> has_norm_differential NT N A psi z (M0 z)) ->
  @is_euclidean_submanifold R n m j S ->
  norm_class GT GN A psi j ->
  forall (y : Y) (l : R), 0 < l -> l <= p0 -> NT y <= zmax ->
  ob y (5* l) `<=` Q ->
  let p := point S in let wt := @local_varifold_weight R n m U V in
  let F := fun z : bundle U => p (pt (set_val z)) in
  let proj := fun f : bundle U -> R =>
    measure_pushforward F (measure_with_density V (real_total_integrand f)) in
  let tilt := proj (aer_tube_tilt tube) in
  let ref := proj (@aer_tube_weight R n m S U Xi D curved) in
  let nu := measure_pushforward p wt in
  let big := psi @` (ob y (4*(5* l))) in
  (forall x, (U `&` measure_support wt) x -> (psi @` A) (p x) -> N (x-p x) <= h) ->
  forall (rho : set Y -> \bar R) (w : Y -> R) (a e d u c : R),
  let f := aer_chart_lift phi psi Q w in
  aer_chart_variation S V Q phi psi q rho ->
  aer_inward_signed_weight y l w ->
  (forall x, 3* l/4 <= mdist y x -> w x = 0) ->
  (rho (ob y (5* l)) <= (c*u)%:E)%E ->
  (tilt big + ref big <= u%:E)%E ->
  aer_mass_excess S nu Ha q%:R f a -> int tilt f e -> int ref f d ->
  forall t, t1 <= t -> (1+c)*u <= exp0 (-t)* l^+m ->
    (k1 = 0 \/ p0+h <= exp0 (-(kappa*t))) ->
    2*a-e-C*d <= 2*(exp0 (-rate q t)*exp0 (-t)* l^+m).
End ContactCellLaw.

Section ContactCellFamily.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Variables (k : R) (S : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T) (curved : bool) (j q : nat)
  (k1 kappa C t1 h zmax p0 : R).
Local Notation area x r := (ob x (2*r)).
Local Notation K x r := (cb x (3*r/2)).

(** Source for [aer_contact_cell_family]: blueprint
    eq:ct:group-budget-sum. The only restrictions needed are
    the open balls carrying the two separated height groups.
    The parameter p0 bounds the physical radii. *)
Definition aer_contact_cell_family :=
  forall (W : set X) (x : Y) (r : R), open W ->
    area x r `<=` A -> K x r `<=` Q -> K x r `<=` area x r ->
    psi @` (area x r) = S `&` W ->
    forall q1, (0 < q1 < q)%N ->
      @aer_contact_cell_law R n m k (S `&` W) (area x r) (K x r)
        phi psi M0 C0 curved j W q1 k1 kappa C t1 h zmax p0.
End ContactCellFamily.
