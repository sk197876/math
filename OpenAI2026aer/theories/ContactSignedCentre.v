(** OpenAI (2026), Theorem 3.1. The signed estimate at the
    centre of a restricted chart in Proposition 4.3. *)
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
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  InwardSignedEstimate InwardHigher ChartVariation.
From Federer Require Import EuclideanRectangularAdjoint NormalConeUP InnerConvex.

From OpenAI2026aer Require Import InwardSignedCentre.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContactSignedCentre.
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
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).

(** Source for [aer_contact_signed_centre]: blueprint sx:signed,
    eq:sx:signed:derivatives to eq:sx:signed:conclusion.
    In either case the bounds on the chart start at the second
    derivative. The first derivative is isometric at zero. *)
Definition aer_contact_signed_centre (curved : bool) (j Q : nat) (k kappa C t0 : R) :=
  forall (S U W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
    (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (sigma : set Y -> \bar R) (l b : R),
  @is_euclidean_submanifold R n m j S ->
  aer_selection_tube k S Xi D curved V P ->
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  open W -> open A -> is_inner_convex A -> psi @` A = S ->
  compact K -> K `<=` A ->
  norm_class GT GN A psi j -> cls A psi j k ->
  (exists M : Hom T E, has_norm_differential NT N A psi 0 M /\
    forall v, N (M v) = NT v) ->
  aer_inward_normal_gauge S A psi j k ->
  aer_chart_variation S V K phi psi Q sigma ->
  0 <= b ->
  (forall x, U x -> measure_support (@local_varifold_weight R n m U V) x ->
    N (x-point S x) <= b) ->
  let F := fun v : bundle U => point S (pt (set_val v)) in
  let proj := fun w : bundle U -> R =>
    measure_pushforward F (measure_with_density V (real_total_integrand w)) in
  let nu := measure_pushforward (point S) (@local_varifold_weight R n m U V) in
  @aer_inward_signed_estimate R m n S nu Ha (proj (aer_tube_tilt tube))
    (proj (@aer_tube_weight R n m S U Xi D curved)) sigma phi psi K Q
    k kappa C t0 0 l (l+b).

(** Source for [aer_contact_signed_centre_curved]: blueprint
    sx:signed and eq:in:bulksigned. The curved case agrees
    with the input to Lemma 8.1. *)
Lemma aer_contact_signed_centre_curved j Q k kappa C t0 :
    aer_contact_signed_centre true j Q k kappa C t0 =
    @aer_inward_signed_centre R n m j Q k kappa C t0.
Proof. by []. Qed.

(** Source for [aer_contact_signed_flat]: blueprint st:curved
    and eq:st:lambda. The flat reference charge vanishes
    before integration, also on the restricted bundle. *)
Lemma aer_contact_signed_flat (S U : set X) (Xi : E -> J) (D : E -> H)
    (v : bundle U) :
    @aer_tube_weight R n m S U Xi D false v = 0.
Proof. by []. Qed.

(** Source for [aer_contact_signed_selection]: blueprint
    st:setting. The variation of projected mass uses the
    manifold, properness, stationarity and projection, all
    independent of the curvature charge. *)
Lemma aer_contact_signed_selection k (S U : set X) (Xi : E -> J)
    (D : E -> H) (curved : bool) (V : set (bundle U) -> \bar R) P :
    aer_selection_tube k S Xi D curved V P ->
    aer_selection_tube k S Xi D true V P.
Proof.
move=> [smooth [tensor [derivative [_ more]]]].
by split=> //; split=> //; split=> //; split=> //.
Qed.
End ContactSignedCentre.
