(** Calderón–Zygmund (1952), Chapter I. Uniform weak type estimate
    for the difference between two regularisations. *)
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
From Federer Require Import RealNormUP HilbertFormCompactness NormRegularity.
From CalderonZygmund1952 Require Import KernelOscillation FiniteMeasureWeak
  ConvolutionWeak KernelDilation ExteriorKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RegularisedWeak.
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
Local Notation hR := (@scalar_absolute_value_norm R).
Variable k : V -> R.

(** Source for [cz_kernel_difference_at]: blueprint eq:weak:epsilon
    and OpenAI Lemma 2.4. Subtract the kernel at scale one. *)
Definition cz_kernel_difference_at (h : R) x := cz_kernel_dilate h k x - k x.

(** Source for [cz_difference_supported]: blueprint eq:weak:support
    and OpenAI Lemma 2.4. Exact agreement outside the unit ball
    localises the convolution. *)
Lemma cz_difference_supported (h : R) :
  cz_exterior_kernel k -> 0 < h -> h <= 1 ->
  forall x, 1 < N x -> cz_kernel_difference_at h x = 0.
Proof.
move=> hom hp h1 x large.
have ip : 0 < h^-1 by rewrite invr_gt0.
have away : 1 < N (h^-1 *: x).
  rewrite inner_normZ (ger0_norm (ltW ip)) mulrC ltr_pdivlMr // mul1r.
  exact (le_lt_trans h1 large).
by rewrite /cz_kernel_difference_at /cz_kernel_dilate
  -(exprVn h m) -(hom x h^-1 ip large away) subrr.
Qed.

(** Source for [cz_regularised_weak]: blueprint thm:weak.
    The same weak constant works at all positive scales below
    one if the square integral bound is uniform. *)
Theorem cz_regularised_weak (P : R) :
  (0 < m)%N -> cz_exterior_kernel k -> norm_class hN hR (fun _ => True) k 1%N ->
  0 <= P ->
  (forall h, 0 < h -> h <= 1 ->
    cz_square_bound vol (fun x y => cz_kernel_difference_at h (x-y)) P) ->
  exists W, 0 <= W /\
    forall (mu : set X -> \bar R) (K E : set X) (U : X -> R) (h t M L : R),
    is_measure mu -> (forall A, borel_set A -> measure_measurable mu A) ->
    compact K -> (mu setT <= M%:E)%E ->
    (forall z x, K z -> E x -> mdist z x <= L) ->
    0 < t -> 0 < h -> h <= 1 ->
    (forall x, E x -> is_measure_integral mu (real_total_integrand
      (fun y => cz_kernel_difference_at h (x-y)*chi K y)) (U x)%:E) ->
    (vol [set x | E x /\ (t < `|U x|)%R] <= (W*M/t)%:E)%E.
Proof.
move=> mp hom smooth pn sq.
have [C [cn dk]] := cz_exterior_derivative hom smooth.
exists (cz_convolution_constant m (C+C) P); split.
- have op := (euclidean_unit_ball_volumeE R m).2.
  have nn := ltW op.
  rewrite /cz_convolution_constant /cz_weak_constant.
  have first := mulr_ge0 nn (exprn_ge0 m (ler0n R 16)).
  have second := mulr_ge0 pn (divr_ge0 (exprn_ge0 m (ler0n R 8)) nn).
  have third := mulr_ge0 (mulr_ge0 (exprn_ge0 m.+1 (ler0n R 6)) (addr_ge0 cn cn)) (ler0n R 5).
  have fourth := addr_ge0 nn (mulr_ge0 (ler0n R 2) (mulr_ge0 nn (exprn_ge0 m (ler0n R 2)))).
  exact (addr_ge0 first (mulr_ge0 (ler0n R 2)
    (addr_ge0 second (mulr_ge0 (mulr_ge0 (ler0n R 2) third) fourth)))).
move=> mu K E U h t M L mm bm ck mass diam tp hp h1 ui.
exact (cz_convolution_weak mp mm bm ck mass diam tp hp (addr_ge0 cn cn) pn
  (cz_difference_bound hp h1 dk) (sq h hp h1) ui).
Qed.

End RegularisedWeak.
