(** Kolasiński, Theorem 10.8, dimensions between one and the
    ambient dimension. Apply Santilli 5.6 on compact cuts of
    the integral density carrier and remove the support-null
    remainder using the lower density bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  MeasureUP MeasureBasic MeasureSupport MeasureAlmostUP MeasureAlmostBasic HausdorffMeasure
  HausdorffClosedCoverAgreement BorelRegularMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement AllardLocalFirstVariation.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import SupportRectifiability SupportDensityCarrier SupportDensityMeasure SupportDensityRectifiable
  SupportNullRemainder DecayStationaryMass DecayCarrierApproximation ComparisonHolderCover.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolderSupportFromDecay.
Variables (R : realType) (d l : nat).
Local Notation m := d.+1.
Local Notation n := (m+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation H := (@hausdorff_measure R X m).
Variable U : set X.
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation A := (@mk2_support_density_carrier R n m U V).
Local Notation S := (measure_support mu `&` U).
Local Notation approximate k alpha := [set z | @santilli_3_8_at_dimension R n m k alpha A z].
Local Notation holder k alpha := (fun B => @mk2_is_holder_submanifold R n m B k alpha).

Theorem mk2_10_8_positive_codimension k (alpha : R) :
  (2 <= m)%N -> (0 < l)%N -> (0 < k)%N -> 0 < alpha < 1 ->
  open U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n m U V U = 0%E ->
  exists C : set (set X), countable C /\ (forall B, C B -> holder k alpha B) /\
    measure_almost_included H S (\bigcup_(B in C) B) /\
    measure_almost_everywhere mu (\bigcup_(B in C) B).
Proof.
move=> m2 l0 k0 alpha_range open_U integral_V stationary.
have measure_H := @hausdorff_measure_is_measure R X m.
have [borel_A carried] := mk2_10_7_integral_density_carrier open_U integral_V.
have measured_A := borel_regular_borel_measurable measure_H (@hausdorff_measure_borel_regular R X m) borel_A.
have [dominated absolutely_continuous] := mk2_10_7_integral_density_measure_comparison open_U integral_V.
have rectifiable := mk2_10_14_integral_density_carrier_rectifiable open_U integral_V.
have locally_finite := mk2_10_14_integral_density_carrier_locally_finite open_U integral_V stationary.
have inside : A `<=` U by move=> x Ax; exact: Ax.1.2.
have approx_mu := @mk2_10_7_density_carrier_santilli_models R d l U V k alpha
  m2 l0 k0 alpha_range open_U integral_V stationary.
have approx_H : measure_almost_everywhere_on H A (approximate k alpha).
  have compare := dominated (A `\` approximate k alpha).
  have same : A `&` (A `\` approximate k alpha) = A `\` approximate k alpha by rewrite setIA setIid.
  rewrite same approx_mu in compare.
  by apply/le_anti/andP; split=> //; exact: measure_nonnegative measure_H _.
have null_S : H (S `\` A) = 0%E.
  apply: (@mk2_10_8_support_null_remainder R n m U V A open_U integral_V.1 carried)=> a [support_a Ua].
  have [density [at_a density1]] := @mk2_9_6_support_density_lower R n m U V a open_U integral_V stationary Ua support_a.
  by exists density; split.
have [C [countable_C [holder_C [_ [covers_S carriers]]]]] := @mk2_10_8_holder_cover_measure R m l k alpha U A mu S
  (ltn0Sn d) l0 alpha_range open_U inside measured_A rectifiable locally_finite approx_H absolutely_continuous null_S.
by exists C; split=> //; split.
Qed.

End HolderSupportFromDecay.
