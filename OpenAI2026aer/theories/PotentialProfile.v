(** OpenAI (2026), Lemma 2.4. A common bound for the smoothing
    function and its coordinate derivatives at unit scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From Federer Require Import EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP TopologicalBorel
  EuclideanClosedBallCompact.
From Federer Require Import TensorUP Hom FiniteCoordinates RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityBilinear
  NormDifferentialScalarProduct NormRegularityOperations NormDifferentialSubtraction
  FiniteNormEquivalence SmoothCompactSet NormCompactScalarSummability
  EuclideanDistributionMeasureContext CompactScalarKernelDirectional
  CompactScalarDirectionalIntegralZero EllipticMixedDirectionals.
From Federer Require Import NormFirstTaylorCompactRemainder NormCompactFunctionBound
  EuclideanCoordinateMetric EuclideanCoordinateTopology NormLinearDomainLaws
  ConvexLocalLipschitz LocalSlopeBound.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial PartialProducts.
From OpenAI2026aer Require Import PotentialTaylor.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialProfile.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation field := (@is_norm_class_one_field R V R^o N abs (fun _ => True)).
Local Notation der := (@has_norm_partial_derivative R m R^o abs).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).
Local Notation integral mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation L := (2 * (m%:R * omega)).
Variables (f : V -> R) (u : 'I_m -> V -> R) (s C : R).

(** Source for [aer_bounded_test]: blueprint eq:lt:distribution-control.
    Record the bounds for the function and its first derivatives
    in the chosen coordinates. *)
Record aer_bounded_test : Prop := {
  aer_test_smooth : smooth f;
  aer_test_supported : cz_supported s f;
  aer_partial_smooth : forall i, smooth (u i);
  aer_partial_supported : forall i, cz_supported s (u i);
  aer_test_partial : forall i, cz_partial i f (u i);
  aer_test_constant : 0 <= C;
  aer_test_bound : forall x, `|f x| <= C;
  aer_partial_bound : forall i x, `|u i x| <= C
}.

End PotentialProfile.

Section ProfileBound.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation field := (@is_norm_class_one_field R V R^o N abs (fun _ => True)).
Local Notation der := (@has_norm_partial_derivative R m R^o abs).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).
Local Notation integral mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation L := (2 * (m%:R * omega)).

(** Source for [aer_bounded_test_exists]: blueprint lt:potential.
    The smoothing function at unit scale is fixed once the
    dimension has been chosen. *)
Lemma aer_bounded_test_exists (f : V -> R) (s : R) :
  smooth f -> cz_supported s f -> exists u C, aer_bounded_test f u s C.
Proof.
move=> sf off.
have [u du] := choice (fun i => cz_partial_exists i sf off).
have su i : smooth (u i) by have [si _ _] := du i.
have ou i : cz_supported s (u i) by have [_ oi _] := du i.
have [b [bp bf]] := aer_test_supremum (norm_class_continuous (sf 0%N)) off.
have [M bm] := choice (fun i =>
  aer_test_supremum (norm_class_continuous (su i 0%N)) (ou i)).
have sn : 0 <= \sum_i M i by apply: sumr_ge0=> i _; exact (ltW (bm i).1).
exists u, (b + \sum_i M i); constructor=> //.
- by move=> i; have [_ _ di] := du i.
- exact (addr_ge0 (ltW bp) sn).
- by move=> x; apply: (le_trans (bf x)); rewrite lerDl.
move=> i x; apply: (le_trans ((bm i).2 x)).
apply: (le_trans (y := \sum_i M i)); last by rewrite lerDr ltW.
rewrite (bigD1 i) //= lerDl.
by apply: sumr_ge0=> j _; exact (ltW (bm j).1).
Qed.

End ProfileBound.
