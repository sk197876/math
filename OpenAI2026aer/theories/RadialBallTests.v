(** OpenAI (2026), Lemma 2.4. The integral of an approximation
    by concentric balls after dilation and translation. *)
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
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial KernelDilation
  WeightedCancellation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialBallTests.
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
Local Notation laws := (@CharacteristicFunction.laws R X).
Variables (I : finType) (r c : I -> R) (f : V -> R) (e0 : R).
Hypotheses (radii : forall i, 0 < r i <= 2) (off : cz_supported 1 f)
  (approx : forall z, `|f z - \sum_i c i * chi (B 0 (r i)) z| <= e0).
Variables (x : V) (h : R) (hp : 0 < h).
Local Notation Q t := (B x (t*h)).
Local Notation rho := (cz_kernel_dilate h f).
Local Notation step := (fun y => \sum_i c i * chi (Q (r i)) y).

(** Source for [aer_scaled_ball]: blueprint lt:potential.
    Reflection about the centre does not change the radius. *)
Lemma aer_scaled_ball (t : R) (y : V) :
  B 0 t (h^-1 *: (x-y)) <-> Q t y.
Proof.
have ip : 0 < h^-1 by rewrite invr_gt0.
by rewrite /metric_closed_ball /= metric_sym !inner_metric_distanceE
  subr0 inner_normZ (ger0_norm (ltW ip)) mulrC ler_pdivrMr.
Qed.

(** Source for [aer_scaled_indicator]: blueprint lt:potential.
    The two characteristic functions agree everywhere. *)
Lemma aer_scaled_indicator (t : R) (y : V) :
  chi (B 0 t) (h^-1 *: (x-y)) = chi (Q t) y.
Proof.
case: (pselect (Q t y))=> hy.
- by rewrite (characteristic_on_set (laws _) ((aer_scaled_ball _ _).2 hy))
    (characteristic_on_set (laws _) hy).
have outside : ~ B 0 t (h^-1 *: (x-y)) by rewrite aer_scaled_ball.
by rewrite (characteristic_off_set (laws _) outside) (characteristic_off_set (laws _) hy).
Qed.

(** Source for [aer_scaled_approximation]: blueprint lt:potential.
    The error vanishes outside the ball of radius twice the
    scale. Clear the power of h in the smoothing kernel. *)
Lemma aer_scaled_approximation y :
  `|h^+m * rho (x-y) - step y| <= e0 * chi (Q 2) y.
Proof.
pose z := h^-1 *: (x-y).
have eq : step y = \sum_i c i * chi (B 0 (r i)) z.
  by apply: eq_bigr=> i _; rewrite /z aer_scaled_indicator.
rewrite eq /cz_kernel_dilate mulrA mulfV ?(gt_eqF (exprn_gt0 m hp)) // mul1r.
case: (pselect (Q 2 y))=> hy.
- by rewrite (characteristic_on_set (laws _) hy) mulr1; exact (approx z).
have far : 2 < N z.
  rewrite ltNge; apply/negP=> le; apply: hy; apply/(aer_scaled_ball 2 y).
  by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
have one : 1 < N z by lra.
have zero : \sum_i c i * chi (B 0 (r i)) z = 0.
  apply: big1=> i _.
  have nx : ~ B 0 (r i) z.
    rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
    by move=> le; move: far; rewrite ltNge (le_trans le (andP (radii i)).2).
  by rewrite (characteristic_off_set (laws _) nx) mulr0.
by rewrite (off one) zero (characteristic_off_set (laws _) hy) mulr0 subrr normr0.
Qed.

(** Source for [aer_ball_test_error]: blueprint lt:potential.
    The same argument applies to the input measure and Lebesgue
    measure. Only the closed balls need a mass formula. *)
Lemma aer_ball_test_error (mu : set X -> \bar R) (b : R) (w : R -> R) :
  is_measure mu -> is_borel_regular_measure mu ->
  (forall z, 0 < z -> mu (Q z) = (w z)%:E) ->
  integral mu (fun y => rho (x-y)) b ->
  `|h^+m * b - \sum_i c i * w (r i)| <= e0 * w 2.
Proof.
move=> mm bm mass bi.
have meas z : measure_measurable mu (Q z).
  exact (borel_regular_borel_measurable mm bm
    (closed_borel_set (@metric_closed_ball_closed R X _ _))).
have one := @real_total_integral_scale R X _ mm _ _ (h^+m) bi.
have many := @cz_sum_integral R X mu mm I (fun i y => c i * chi (Q (r i)) y)
  (fun i => c i * w (r i))
  (fun i => cz_constant_integral mm _ (meas _) (mass _ (andP (radii i)).1)).
have ci := cz_constant_integral mm e0 (meas 2) (mass 2 (ltr0n R 2)).
exact (cz_integral_bound mm (real_total_integral_subtract mm one many) ci aer_scaled_approximation).
Qed.

End RadialBallTests.
