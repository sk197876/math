(** OpenAI (2026), Lemma 8.1. The centred case of Theorem 3.1. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardSignedCentre.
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


(** Source for [aer_inward_normal_gauge]: blueprint st:scaling,
    eq:st:frame-class, eq:st:gauge, eq:st:chart-bound and
    eq:st:gauge-bound. Write the operator bounds on the normal
    frame and the normal connection on arbitrary vectors. *)
Definition aer_inward_normal_gauge (S : set X) (A : set Y) (psi : T -> E)
    (j : nat) (k : R) :=
  exists (Z : T -> ZV) (DZ : T -> Hom T ZV),
    [ /\ norm_class GT gz A Z (j-2)%N,
      is_norm_class_one_field NT oz A Z DZ,
      (forall x, A x -> range (Z x) = inner_normal_cone N B S (psi x)),
      (forall x, A x -> forall v w, B (Z x v) (Z x w) = BZ v w) &
      forall x, A x -> forall u v,
        N (DZ x u v) <= k*NT u*NZ v /\
        NZ (adj (Z x) (DZ x u v)) <= k^+2*NT x*NT u*NZ v ].

(** Source for [aer_inward_signed_centre]: blueprint sx:signed,
    eq:sx:signed:derivatives to eq:sx:signed:conclusion. This is
    the case of the curved reference, the centre zero and equal
    physical radii. The number b ranges over upper bounds for
    the physical height on the support. The derivative of the
    chart is isometric at zero. *)
Definition aer_inward_signed_centre (j Q : nat) (k kappa C t0 : R) :=
  forall (S U W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
    (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (sigma : set Y -> \bar R) (l b : R),
  @is_euclidean_submanifold R n m j S ->
  aer_selection_tube k S Xi D true V P ->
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
    (proj (@aer_tube_weight R n m S U Xi D true)) sigma phi psi K Q
    k kappa C t0 0 l (l+b).
End InwardSignedCentre.
