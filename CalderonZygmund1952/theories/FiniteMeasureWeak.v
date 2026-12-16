(** Calderón–Zygmund (1952), Chapter I. The weak estimate for
    a kernel regularised at a fixed scale and a finite measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import TopologicalBorel MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From CalderonZygmund1952 Require Import StoppingRadii StoppingCells CellIntegrals
  GoodDensity WeightedCancellation CellCancellation CancellationTail
  BadMajorant StoppingCover BadEstimate WeakMajorant.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteMeasureWeak.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Variables (mu vol : set X -> \bar R).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).

(** Source for [cz_square_bound]: blueprint eq:weak:L2.
    Only finite sums of multiples of ball indicators are used.
    P is the square of the operator norm bound. *)
Definition cz_square_bound (k : X -> X -> R) (P : R) :=
  forall (I : finType) (a : I -> X) (r c : I -> R) (d : R),
    let f y := \sum_i c i * chi (B (a i) (r i)) y in
    (forall i, 0 < r i) -> (forall i, 0 <= c i) ->
    int (fun y => (f y)^+2) d ->
    exists (G : X -> R) u,
      [ /\ forall x, int (fun y => k x y * f y) (G x),
           int (fun x => (G x)^+2) u & u <= P*d ].

(** Source for [cz_weak_constant]: blueprint thm:weak, last
    display. The three terms account for the enlarged balls,
    the bounded density and the difference of the measures. *)
Definition cz_weak_constant (D C P : R) :=
  D*16^+m + 2*(P*(8^+m/D) + 2*C*(D+2*(D*2^+m))).

Hypotheses (mp : (0 < m)%N) (mm : is_measure mu) (mv : is_measure vol)
  (bm : forall E, borel_set E -> measure_measurable mu E)
  (meas : forall x s, measure_measurable vol (B x s)).
Variables (D t h : R).
Hypotheses (dp : 0 < D) (tp : 0 < t) (hp : 0 < h)
  (volume : forall x s, 0 < s -> vol (B x s) = (D*s^+m)%:E).

(** Source for [cz_finite_measure_weak]: blueprint thm:weak,
    eq:weak:inclusion through eq:weak:A3. Apply the decomposition
    directly to a measure on K. The input is integrated only
    over K. The conclusion is local on E with a bound independent
    of K, the observation radius L and the smoothing scale h. *)
Theorem cz_finite_measure_weak (K E : set X) (k : X -> X -> R) (U : X -> R)
    (M L C P : R) :
  compact K -> (mu setT <= M%:E)%E ->
  (forall z x, K z -> E x -> mdist z x <= L) ->
  0 <= C -> 0 <= P -> cz_kernel_oscillation h k C -> cz_square_bound k P ->
  (forall x, E x ->
    is_measure_integral mu (real_total_integrand (fun y => k x y * chi K y)) (U x)%:E) ->
  (vol [set x | E x /\ (t < `|U x|)%R] <= (cz_weak_constant D C P*M/t)%:E)%E.
Proof.
move=> ck mass diam cn pn osc sq ui.
have [I [a [r [w [A cells]]]]] := cz_measure_cells mp mm bm tp hp mass ck.
have rp i : 0 < r i.
  have [lo _ _] := cz_radius cells i; exact (lt_le_trans hp lo).
have sum : (\sum_i w i) <= M.
  rewrite -lee_fin -(cz_total cells).
  exact (le_trans (measure_mono mm (@subsetT X K)) mass).
have [d [di db]] := cz_density_square hp dp cells mv (fun i => meas _ _)
  (fun i => volume _ (rp i)).
have avg i := (andP (cz_average_bound hp dp cells i).2).1.
have [G [u [gi gu ub]]] := sq I a r (cz_average m D r w) d rp avg di.
have [H [b [hi hn bound hb]]] := cz_bad_estimate hp dp cells mm mv bm meas volume
  cn osc diam ui (fun x _ => gi x).
have mb x s := bm (closed_borel_set (@metric_closed_ball_closed R X x s)).
have up x s (sp : 0 < s) : (vol (B x s) <= (D*s^+m)%:E)%E by rewrite volume.
have small := cz_exceptional_volume mm mv tp hp (ltW dp) mb up
  (cz_radius cells) (@cz_disjoint _ _ _ _ _ _ _ _ _ _ _ cells).
have en : (0 <= (D*16^+m/t)%:E)%E by
  rewrite lee_fin divr_ge0 ?mulr_ge0 ?exprn_ge0 ?ler0n ?ltW.
have exc := le_trans small (lee_wpmul2l en mass).
rewrite -EFinM mulrAC in exc.
apply: (cz_weak_majorant mv tp gu hi hn bound exc).
- apply: (le_trans ub).
  rewrite -!mulrA; apply: (ler_wpM2l pn); apply: (le_trans db).
  rewrite !mulrA; apply: (ler_wpM2l _ sum).
  by rewrite mulr_ge0 ?divr_ge0 ?exprn_ge0 ?ler0n ?ltW.
apply: (le_trans hb); apply: (ler_wpM2l _ sum).
by rewrite !mulr_ge0 ?addr_ge0 ?mulr_ge0 ?exprn_ge0 ?ler0n ?cn ?ltW.
Qed.

End FiniteMeasureWeak.
