(** OpenAI (2026), Theorem 3.1 and proof of Proposition 4.3.
    Interior balls in the inherited chart. *)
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
From Federer Require Import RealNormUP NormClassOneLaws NormDifferentialDirectional
  NormDifferentialLocal InnerNormInequalities InnerNormDifferential NormOpenDomainLaws.
From OpenAI2026aer Require Import ContactSignedCentre ContactSlope.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContactInterior.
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

Local Notation cb := (@metric_closed_ball R Y).

(** Source for [aer_contact_interior_metric]: blueprint
    eq:st:centre. Express the metric bound directly on
    vectors in the base. The original origin may lie
    outside an inherited chart. *)
Definition aer_contact_interior_metric (A : set Y) (psi : T -> E) (k : R) :=
  forall z, A z -> exists M : Hom T E,
    has_norm_differential NT N A psi z M /\
    forall u, `|N (M u)-NT u| <= k*NT z*NT u.

(** Source for [aer_contact_interior_reference]: blueprint
    eq:st:centre. Keep the same comparison isometry after
    restricting the chart, even when zero is outside it. *)
Definition aer_contact_interior_reference (A : set Y) (psi : T -> E) (k : R) :=
  exists I : Hom T E, (forall v, N (I v) = NT v) /\
    forall z, A z -> exists M : Hom T E,
      has_norm_differential NT N A psi z M /\
      forall u, N (M u-I u) <= k*NT z*NT u.

(** Source for [aer_contact_interior_reference_metric]: blueprint
    eq:st:centre. Apply the reverse triangle inequality. *)
Lemma aer_contact_interior_reference_metric (A : set Y) (psi : T -> E) (k : R) :
    aer_contact_interior_reference A psi k -> aer_contact_interior_metric A psi k.
Proof.
move=> [I [iso bound]] z az; have [M [di le]] := bound _ az.
exists M; split=> // u.
have near := le_trans (inner_norm_reverse_triangle hB _ _) (le u).
by rewrite (iso u) in near.
Qed.

(** Source for [aer_contact_signed_interior]: blueprint
    eq:sx:signed:derivatives to eq:sx:signed:conclusion.
    The parameter p0 is the scale of the original chart.
    The ball at y has physical radius l. *)
Definition aer_contact_signed_interior (curved : bool) (j Q : nat)
    (k kappa C t0 : R) :=
  forall (S U W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
    (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (sigma : set Y -> \bar R) (p0 b : R) (y : Y) (l : R),
  @is_euclidean_submanifold R n m j S ->
  aer_selection_tube k S Xi D curved V P ->
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  open W -> open A -> is_inner_convex A -> psi @` A = S ->
  compact K -> K `<=` A ->
  norm_class GT GN A psi j -> cls A psi j k ->
  aer_contact_interior_reference A psi k ->
  aer_contact_interior_metric A psi k ->
  aer_inward_normal_gauge S A psi j k ->
  aer_chart_variation S V K phi psi Q sigma ->
  0 <= b ->
  (forall x, U x -> measure_support (@local_varifold_weight R n m U V) x ->
    N (x-point S x) <= b) ->
  l <= p0 -> cb y (4* l) `<=` cb 0 (4* p0) ->
  let F := fun v : bundle U => point S (pt (set_val v)) in
  let proj := fun w : bundle U -> R =>
    measure_pushforward F (measure_with_density V (real_total_integrand w)) in
  let nu := measure_pushforward (point S) (@local_varifold_weight R n m U V) in
  @aer_inward_signed_estimate R m n S nu Ha (proj (aer_tube_tilt tube))
    (proj (@aer_tube_weight R n m S U Xi D curved)) sigma phi psi K Q
    k kappa C t0 y l (p0+b).

(** Source for [aer_contact_interior_reference_centre]: blueprint
    eq:st:centre and eq:sx:signed:derivatives. The bound
    follows on a convex chart from the estimate on the
    second differential and the isometry at zero. *)
Lemma aer_contact_interior_reference_centre (j : nat) (k : R) (A : set Y) (psi : T -> E) :
    (2 <= j)%N -> 0 <= k -> is_inner_convex A ->
    norm_class GT GN A psi j -> cls A psi j k ->
    (exists M : Hom T E, has_norm_differential NT N A psi 0 M /\
      forall u, N (M u) = NT u) ->
    aer_contact_interior_reference A psi k.
Proof.
move=> jp kn convex reg high [M [di iso]].
have one := leq_trans (leqnSn 1) jp.
have [D field] := (@norm_class_firstP R T E NT N GT GN A psi).1 (norm_class_lower one reg).
have dm x (ax : A x) := norm_class_one_differential field ax.
have az := norm_domain_interior_member GT (norm_differential_interior di).
have eqn := norm_differential_unique GT GN (dm _ az) di.
exists M; split=> // z za; exists (D z); split; first exact (dm _ za).
move=> u.
have diff := @aer_contact_slope R T E NT N GT GN A psi j k D jp kn convex
  reg high dm z 0 za az u.
by rewrite subr0 eqn in diff.
Qed.

(** Source for [aer_contact_interior_centre]: blueprint
    eq:st:centre and eq:sx:signed:derivatives. The bound
    follows on a convex chart from the estimate on the
    second differential and the isometry at zero. *)
Lemma aer_contact_interior_centre (j : nat) (k : R) (A : set Y) (psi : T -> E) :
    (2 <= j)%N -> 0 <= k -> is_inner_convex A ->
    norm_class GT GN A psi j -> cls A psi j k ->
    (exists M : Hom T E, has_norm_differential NT N A psi 0 M /\
      forall u, N (M u) = NT u) ->
    aer_contact_interior_metric A psi k.
Proof.
move=> jp kn convex reg high iso.
exact (aer_contact_interior_reference_metric
  (aer_contact_interior_reference_centre jp kn convex reg high iso)).
Qed.

(** Source for [aer_contact_interior_signed_centre]: blueprint
    sx:new-reading. The centred estimate is the case in
    which the two radii are equal. *)
Lemma aer_contact_interior_signed_centre curved j q k kappa C t0 :
    (2 <= j)%N -> aer_contact_signed_interior curved j q k kappa C t0 ->
    @aer_contact_signed_centre R n m curved j q k kappa C t0.
Proof.
move=> jp signed S U W A K phi psi tube Xi D V P sigma l b
  surface geo chart ow oa convex image ck ka reg high iso frame var hn height.
have ref := aer_contact_interior_reference_centre jp (aer_tube_curvature tube) convex reg high iso.
have metric := aer_contact_interior_reference_metric ref.
exact (signed S U W A K phi psi tube Xi D V P sigma l b 0 l surface geo chart
  ow oa convex image ck ka reg high ref metric frame var hn height (lexx _) (@subset_refl _ _)).
Qed.
End ContactInterior.
