(** Calderón–Zygmund (1952), Chapter I. Weak type estimate
    for a regularised convolution operator. *)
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
From CalderonZygmund1952 Require Import KernelOscillation FiniteMeasureWeak.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionWeak.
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

(** Source for [cz_convolution_constant]: blueprint thm:weak.
    The oscillation constant includes the factors from the
    segment estimate and the fivefold enlargement. *)
Definition cz_convolution_constant (C P : R) :=
  cz_weak_constant m omega (6^+m.+1*C*5) P.

(** Source for [cz_convolution_weak]: blueprint thm:weak,
    applied to the family of regularised kernels used in
    OpenAI Lemma 2.4. The integral is against a finite measure. *)
Theorem cz_convolution_weak (mu : set X -> \bar R) (K E : set X)
    (k : V -> R) (U : X -> R) (h t M L C P : R) :
  (0 < m)%N -> is_measure mu -> (forall A, borel_set A -> measure_measurable mu A) ->
  compact K -> (mu setT <= M%:E)%E ->
  (forall z x, K z -> E x -> mdist z x <= L) ->
  0 < t -> 0 < h -> 0 <= C -> 0 <= P ->
  cz_kernel_derivative h C k -> cz_square_bound vol (fun x y => k (x-y)) P ->
  (forall x, E x ->
    is_measure_integral mu (real_total_integrand (fun y => k (x-y)*chi K y)) (U x)%:E) ->
  (vol [set x | E x /\ (t < `|U x|)%R] <= (cz_convolution_constant C P*M/t)%:E)%E.
Proof.
move=> mp mm bm ck mass diam tp hp cn pn dk sq ui.
have meas x s : measure_measurable vol (B x s).
  exact (borel_regular_borel_measurable mv (euclidean_lebesgue_borel_regular R m)
    (closed_borel_set (@metric_closed_ball_closed R X x s))).
have volume x s (sp : 0 < s) : vol (B x s) = (omega*s^+m)%:E :=
  euclidean_closed_ball_normalized_volume x (ltW sp).
have nn : 0 <= 6^+m.+1*C*5 by rewrite !mulr_ge0 ?exprn_ge0 ?ler0n ?cn.
exact (cz_finite_measure_weak mp mm mv bm meas (euclidean_unit_ball_volumeE R m).2
  tp hp volume ck mass diam nn pn (@cz_kernel_difference R m h C k hp cn dk) sq ui).
Qed.

End ConvolutionWeak.
