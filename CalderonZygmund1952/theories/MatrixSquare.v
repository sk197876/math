(** Calderón–Zygmund (1952), Chapter I. The square estimate for
    a compact smooth field with symmetric differential. *)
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
From Federer Require Import NormRegularityFiniteSum.
From CalderonZygmund1952 Require Import CompactPartial ScalarConvolution
  ConvolutionEnergy YoungConvolution FiniteMeasureWeak BallInput.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MatrixSquare.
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
Variables (s : R) (F : 'I_m -> V -> R) (A : 'I_m -> 'I_m -> V -> R).
Local Notation tr := (fun z => \sum_i A i i z).
Hypotheses (sf : forall j, smooth (F j)) (ofr : forall j, cz_supported s (F j))
  (sa : forall i j, smooth (A i j)) (oa : forall i j, cz_supported s (A i j))
  (grad : forall i j, cz_partial i (F j) (A i j))
  (sym : forall i j, A i j = A j i).

(** Source for [cz_trace_smooth]: blueprint eq:weak:L2.
    The trace is smooth and vanishes off the same ball. *)
Lemma cz_trace_smooth : smooth tr /\ cz_supported s tr.
Proof.
split.
- move=> n.
  apply: (@norm_class_finite_sum R V R^o N abs hN hR (fun _ => True)
    [the finType of 'I_m] (fun i => A i i) n).
  + by move=> x _; exists 1; split=> //; exact: ltr01.
  by move=> i; exact: sa.
by move=> x far; rewrite /= big1 // => i _; exact (@oa i i x far).
Qed.

(** Source for [cz_matrix_square_bound]: blueprint eq:weak:L2.
    Apply the energy identity to the convolved field. A smooth
    majorant of its original trace supplies the constant by
    Young's inequality. *)
Theorem cz_matrix_square_bound (q : V -> R) (b : R) :
  smooth q -> cz_supported s q ->
  (forall z, `|tr z| <= q z) -> int q b -> 0 < b ->
  forall i j, cz_square_bound vol (fun x y => A i j (x-y)) (b^+2).
Proof.
move=> sq oq dom qi bp i j I a r c d f rp cn di.
have [st ot] := cz_trace_smooth.
have fi := cz_ball_input_integral a c rp.
have fs := @cz_ball_input_supported R m I a r c rp.
apply: (cz_convolution_energy sf ofr sa oa grad sym (cz_scalar_field fi) fs _ i j).
move=> g gi.
exact (cz_young_convolution (cz_ball_input_borel a r c) fi fs di st ot sq oq dom qi bp gi).
Qed.

End MatrixSquare.
