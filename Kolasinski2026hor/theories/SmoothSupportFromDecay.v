(** Kolasiński, Corollary 10.14, positive codimension. Apply
    Lemma 10.16(b) to the positive-integer density carrier with
    the conclusions of the approximate differentiability lemma. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  MeasureUP MeasureBasic MeasureSupport MeasureAlmostUP MeasureAlmostBasic HausdorffMeasure
  HausdorffClosedCoverAgreement BorelRegularMeasureUP FiniteInnerSmoothSubmanifoldUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement AllardLocalFirstVariation AllardMonotonicityDensity.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import SupportDensityCarrier SupportDensityMeasure SupportDensityRectifiable
  SupportNullRemainder DecayStationaryMass ComparisonSmoothCover.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothSupportFromDecay.
Variables (R : realType) (m l : nat).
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
Local Notation smooth := (@is_euclidean_smooth_submanifold R n m).
Local Notation approx k := [set z | @santilli_3_8_at_dimension R n m k (1/2) A z].

Theorem mk2_10_14_positive_codimension_of_approximate_differentiability :
  (2 <= m)%N -> (0 < l)%N -> open U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n m U V U = 0%E ->
  (forall k, (0 < k)%N -> measure_almost_everywhere_on mu A (approx k)) ->
  exists C : set (set X), countable C /\ (forall B, C B -> smooth B) /\
    measure_almost_included H S (\bigcup_(B in C) B) /\
    measure_almost_everywhere mu (\bigcup_(B in C) B).
Proof.
move=> m2 l0 open_U integral_V stationary approx_mu.
have m0 : (0 < m)%N := ltn_trans (ltn0Sn 0) m2.
have measure_H := @hausdorff_measure_is_measure R X m.
have [borel_A carried] := mk2_10_7_integral_density_carrier open_U integral_V.
have measured_A := borel_regular_borel_measurable measure_H (@hausdorff_measure_borel_regular R X m) borel_A.
have [dominated absolutely_continuous] := mk2_10_7_integral_density_measure_comparison open_U integral_V.
have rectifiable := mk2_10_14_integral_density_carrier_rectifiable open_U integral_V.
have locally_finite := mk2_10_14_integral_density_carrier_locally_finite open_U integral_V stationary.
have inside : A `<=` U by move=> x Ax; exact: Ax.1.2.
have approx_H k (k0 : (0 < k)%N) : measure_almost_everywhere_on H A (approx k).
  have compare := dominated (A `\` approx k).
  have same : A `&` (A `\` approx k) = A `\` approx k by rewrite setIA setIid.
  rewrite same (approx_mu k k0) in compare.
  by apply/le_anti/andP; split=> //; exact: measure_nonnegative measure_H _.
have null_S : H (S `\` A) = 0%E.
  apply: (@mk2_10_8_support_null_remainder R n m U V A open_U integral_V.1 carried)=> a [support_a Ua].
  have [d [density d1]] := @mk2_9_6_support_density_lower R n m U V a open_U integral_V stationary Ua support_a.
  by exists d; split.
have [C [countable_C [smooth_C [_ [covers_S carriers]]]]] := @mk2_10_13_2_measure R m l U A mu S
  m0 l0 open_U inside measured_A rectifiable locally_finite approx_H absolutely_continuous null_S.
by exists C; split=> //; split.
Qed.

End SmoothSupportFromDecay.
