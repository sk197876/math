(** OpenAI (2026), Lemma 5.5. Choice of the band. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessMaximum.

From OpenAI2026aer Require Import ExcessCrossing SignedExcessRates
  SeparationScale BandChoice GridLevels ExcessBarrier ExcessMerger
  ExcessSchedule ExcessMergeRate ExcessBandCap.
From Federer Require Import RealPower.

From mathcomp Require Import realfun.
From OpenAI2026aer Require Import ExcessBandPlan ExcessState ExcessAttempt ExcessStageEnd
  ExcessFuture ExcessLevels ExcessRun ExcessBank ExcessPath ExcessPropagation
  ExcessStagePath ExcessBandPassage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessBands.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables (Q : nat) (T H : R) (N : nat) (B : nat -> R) (eps C d : R).
Local Notation pow := (@real_power R).
Local Notation x := (@aer_signed_rate R Q.+1 T).
Local Notation a0 := (x^+2).
Local Notation c := (4^+Q*H).
Local Notation cap := (@aer_excess_band_cap R Q T H N B).
Local Notation X0 := (@aer_iterated_exp R).
Local Notation b := (@aer_separation_scale R Q).
Local Notation next := (@aer_excess_merge_coefficient R).


Variables (u v z e L0 L1 C0 c0 Q0 h : R) (I A W Z dA f D Y R0 J : line -> line).
Local Notation path := (fun t => v <= t <= e).
Local Notation a := (fun t => 2*t-L (I t)).
Local Notation G := (fun t => c0*((L (a t))^+2/a t)).
Local Notation cost := (fun t => ((a t)^+20)^-1*I t).
Local Notation M := (32*(L1+1)).
Hypotheses (ep : 0 < eps) (hp : 0 <= H) (cn : 0 <= C) (dn : 0 <= d)
  (wide : 3*C+2*d <= H) (xp : 2 <= x)
  (ln : 1 <= L a0) (high : X0 (Q * 2)%N 0 <= (L a0)^+3)
  (bands : @aer_band_spacing R Q T c (eps/2) B)
  (single : Q.+1 = 1%N -> x^+N <= pow (B 0%N) eps)
  (run : @aer_excess_run R v z T a0 10 x L0 A W e I)
  (bank : @aer_excess_balance R u z Q0 A Z dA f D Y R0 J)
  (uv : u <= v) (a1 : 64 <= a0) (lower : L L0 <= a0)
  (ln1 : 0 <= L1) (low : M <= a0) (pos : 0 < h)
  (rate : forall t, path t -> `|f t| <= L1*I t)
  (pay : forall t, path t -> J t <= cost t)
  (reserve : forall t, path t -> J t <= I t/4)
  (speed : forall t r, path t -> path r ->
    `|a t-a r| <= L1* `|t-r| /\ `|f t/I t-f r/I r| <= L1* `|t-r|)
  (scalar : forall t, path t -> A t <= C0*(D t+Y t)+cost t).

Variables (X : metricType R) (U : seq X -> line -> line)
  (lists : R -> set X) (ready : R -> R -> R -> Prop).
Local Notation S := (fun i => E (d*b (2*B i))).
Local Notation state := (@aer_excess_state R X 20 Q v a0 M h a I Z f U lists).
Local Notation tol := (fun p t => p*h*Num.sqrt (I t)).
Local Notation well := (fun (V : seq X) => (0 < size V <= Q.+1)%N).
Local Notation split0 := (fun (V : seq X) p i t => forall y z, y \in V -> z \in V -> y != z ->
  S i* p*Num.sqrt (I t) <= mdist y z).
Local Notation w := (fun p t => (aer_excess_inverse_coefficient p (a t))^-1).
Local Notation multi := (fun (V : seq X) => (1 < size V)%N).
Hypotheses
  (un : forall t, path t -> forall V, uniq V -> well V -> 0 <= U V t)
  (transport : forall t, path t -> forall V, uniq V -> well V ->
    forall s p, 1 <= s -> 1 <= p ->
    forall V0, uniq V0 -> (0 < size V0 < size V)%N ->
    (forall y, y \in V -> exists z, z \in V0 /\ mdist y z <= s* p*Num.sqrt (I t)) ->
    U V0 t <= C*(U V t+s^+2* p^+2*I t))
  (cu : forall t, path t -> forall V, uniq V -> well V -> {for t, continuous (U V)})
  (overlap : forall t, path t -> forall p, M <= p -> exists r, 0 < r /\
    forall y, path y -> `|y-t| < r ->
    (forall x, lists t x -> exists z, lists y z /\ mdist x z <= tol p t) /\
    (forall z, lists y z -> exists x, lists t x /\ mdist z x <= tol p t))
  (space : forall i, (i <= Q)%N -> 1 < B i -> B i <= T -> 4*h < S i)
  (covered : forall t, path t -> forall V p, uniq V -> well V -> M <= p ->
    p <= T -> U V t <= 2* p*I t ->
    forall x, lists t x -> exists y, y \in V /\ mdist y x <= tol p t)
  (bound : forall i, (i <= Q)%N -> 1 < B i -> B i <= T -> pow (B i) eps <= T)
  (moment : forall t, path t -> forall i, (i <= Q)%N -> 1 < B i -> B i <= T ->
    a t <= 2*B i -> forall V p, uniq V -> well V -> M <= p ->
    p <= pow (B i) eps -> split0 V p i t -> U V t <= 2* p*I t ->
    (forall y, y \in V -> exists x, lists t x /\ mdist y x <= tol p t) ->
    exists dU H0, [ /\ 0 <= H0 <= D t, diff (U V) t dU,
      dU <= 2*D t+(10*H0+cost t),
      4*w p t*D t <= R0 t+4*(w p t)^+2*U V t+2*w p t*(10*H0+cost t) &
      ((multi V = false -> H0 = 0) /\
      (multi V -> 0 <= G t /\ 40 <= a t/64*G t /\ f t+G t*H0 <= cost t)) /\
      ready (B i) t H0 ]).

(** Source for [aer_excess_bands]: blueprint ex:bands.
    The estimate used at a witness is retained only on
    the traversal. The bound on the derivative of the
    source extends back to the initial threshold. *)
Theorem aer_excess_bands :
    (exists V p, [ /\ well V, state V p v & p <= cap 0%N ]) ->
    exists i, (i <= Q)%N /\ a v <= B i/2 /\
    exists (m : bool) s t J0, [ /\ t <= e,
      @aer_excess_path R m 20 v s t a0 (B i) 10 L1 C0 c0 Q0
        a I A Z dA f D Y J0,
      m = false -> forall y, s <= y <= t -> J0 y = 0 &
      forall y, s <= y <= t -> ready (B i) y (J0 y) ].
Proof.
move=> init.
have [ve ez] := andP (aer_excess_run_time run).
have env := aer_excess_run_envelope run.
have fin := aer_excess_run_value run.
have ca t (it : path t) := aer_excess_level_continuity env fin it.
have ci t (it : path t) := aer_excess_continuous env it.
have bottom t (it : path t) := (andP (aer_excess_run_levels run it)).1.
have ends : a v <= a0+a0 /\ a e = T/2.
  split; last exact (aer_excess_run_end run).
  exact (le_trans (aer_excess_run_start run) (lerD (lexx _) lower)).
have zs t (it : path t) : 0 <= Z t <= I t.
  have it0 := introT andP (conj (le_trans uv (andP it).1) (le_trans (andP it).2 ez)).
  have [zn za] := andP (aer_excess_balance_order bank it0).
  exact (introT andP (conj zn (le_trans za (aer_excess_envelope_order env it)))).
have m1 : 1 <= M by rewrite mulrDr mulr1; move: ln1; lra.
have pass := @aer_excess_band_passage R Q T H N B eps C d v e a ep hp cn dn wide xp
  ln high bands single (ltW ve) ca ends bottom 20 X M h I Z f G D U lists ready
  a1 m1 (ltW pos) ci zs un transport.
have cross i (iq : (i <= Q)%N) (big : 1 < B i) (top : B i <= T)
    V p l r (sz : (0 < size V)%N) (valid : state V p l) (pb : p <= pow (B i) eps)
    (vl : v <= l) (lr : l <= r) (re : r <= e)
    (lo : forall t, l <= t <= r -> a t <= 2*B i)
    (sep : forall t, l <= t <= r -> split0 V p i t) :
    state V p r /\ exists A0,
      @aer_excess_stage_values R X 20 a I f V l r G D (ready (B i)) A0.
  have inc t (it : l <= t <= r) : path t :=
    introT andP (conj (le_trans vl (andP it).1) (le_trans (andP it).2 re)).
  have sp := aer_excess_state_price valid.
  have ok := introT andP (conj sz (aer_excess_state_size valid)).
  have unique := aer_excess_state_unique valid.
  have pt := le_trans pb (@bound i iq big top).
  apply: (@aer_excess_propagation R X Q V p h (S i) 20 L1 10 Q0 l r u v z e T L0 a0 x
    I A W Z dA f D Y R0 J G U lists (ready (B i)) run bank uv vl lr re
    isT (lexx _) ln1 low rate pay pos (@space i iq big top) valid _ sep).
  - exact (fun t it => @cu t (inc _ it) V unique ok).
  - exact (fun t it => @covered t (inc _ it) V p unique ok sp pt).
  - move=> t it; have [g [gp move0]] := @overlap _ (inc _ it) p sp.
    by exists g; split=> // y iy; exact (move0 y (inc _ iy)).
  exact (fun t it => @moment _ (inc _ it) i iq big top (lo _ it) V p
    unique ok sp pb (sep _ it)).
have [i [iq [lv [V [p [l [s [t [valid [vl [ls [te [left [right [all prop]]]]]]]]]]]]]]] :=
  pass cross init.
have inc y (iy : s <= y <= t) : path y :=
  introT andP (conj (le_trans (le_trans vl (andP ls).1) (andP iy).1)
    (le_trans (andP iy).2 te)).
have [J0 [main one win]] := @aer_excess_stage_path R u v z e T a0 10 x L0 Q0 L1
  A W I Z dA f D Y R0 J (ler0n R 10) uv (le_trans (ler0n R 64) a1)
  run bank reserve speed 20 Q X V p l s t (B i) C0 c0 M h U lists (ready (B i))
  vl ls te left right all (fun y iy => @scalar y (inc _ iy)) valid prop.
by exists i; split=> //; split=> //; exists (multi V),s,t,J0.
Qed.
End ExcessBands.
