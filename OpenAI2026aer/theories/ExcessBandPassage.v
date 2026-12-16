(** OpenAI (2026), Lemma 5.5. Passage to an unbroken traversal. *)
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
From OpenAI2026aer Require Import ExcessBandPlan ExcessState ExcessAttempt ExcessStageEnd.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessBandPassage.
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

Variables (v e : R) (a : line -> line).
Local Notation path := (fun t => v <= t <= e).
Hypotheses (ep : 0 < eps) (hp : 0 <= H) (cn : 0 <= C) (dn : 0 <= d)
  (wide : 3*C+2*d <= H) (xp : 2 <= x)
  (ln : 1 <= L a0) (high : X0 (Q * 2)%N 0 <= (L a0)^+3)
  (bands : @aer_band_spacing R Q T c (eps/2) B)
  (single : Q.+1 = 1%N -> x^+N <= pow (B 0%N) eps)
  (ve : v <= e)
  (ca : forall t, path t -> {for t, continuous a})
  (ends : a v <= a0+a0 /\ a e = T/2)
  (floor0 : forall t, path t -> a0 <= a t).


Variables (P : nat) (X : metricType R) (M h : R) (I Z f G D : line -> line)
  (U : seq X -> R -> R) (lists : R -> set X) (ready : R -> R -> R -> Prop).
Local Notation S := (fun i => E (d*b (2*B i))).
Local Notation state := (@aer_excess_state R X P Q v a0 M h a I Z f U lists).
Local Notation values := (fun i W l r =>
  @aer_excess_stage_values R X P a I f W l r G D (ready (B i))).
Local Notation split0 := (fun (W : seq X) p i t => forall y z, y \in W -> z \in W -> y != z ->
  S i* p*Num.sqrt (I t) <= mdist y z).

Hypotheses (a1 : 64 <= a0) (m1 : 1 <= M) (hn : 0 <= h)
  (ci : forall t, path t -> {for t, continuous I})
  (zs : forall t, path t -> 0 <= Z t <= I t)
  (un : forall t, path t -> forall W, uniq W -> (0 < size W <= Q.+1)%N -> 0 <= U W t)
  (transport : forall t, path t -> forall W, uniq W -> (0 < size W <= Q.+1)%N ->
    forall u p, 1 <= u -> 1 <= p ->
    forall V, uniq V -> (0 < size V < size W)%N ->
    (forall y, y \in W -> exists z, z \in V /\ mdist y z <= u* p*Num.sqrt (I t)) ->
    U V t <= C*(U W t+u^+2* p^+2*I t))
  (cross : forall i, (i <= Q)%N -> 1 < B i -> B i <= T ->
    forall W p l r, (0 < size W)%N -> state W p l -> p <= pow (B i) eps ->
    v <= l -> l <= r -> r <= e ->
    (forall t, l <= t <= r -> a t <= 2*B i) ->
    (forall t, l <= t <= r -> split0 W p i t) ->
    state W p r /\ exists A, values i W l r A).

(** Source for [aer_excess_band_passage]: blueprint ex:bands.
    The merger threshold uses the upper level of the
    candidate band. Its only time dependence is through
    the square root of the envelope. *)
Theorem aer_excess_band_passage :
    (exists W p, [ /\ (0 < size W <= Q.+1)%N, state W p v & p <= cap 0%N ]) ->
    exists i, (i <= Q)%N /\ a v <= B i/2 /\
    exists W p l u r, state W p l /\ v <= l /\ l <= u < r /\ r <= e /\
      a u = B i /\ a r = 2*B i /\
      (forall t, u <= t <= r -> B i <= a t <= 2*B i) /\
      exists A, values i W l r A.
Proof.
move=> init.
pose out i := a v <= B i/2 /\
    exists W p l u r, state W p l /\ v <= l /\ l <= u < r /\ r <= e /\
      a u = B i /\ a r = 2*B i /\
      (forall t, u <= t <= r -> B i <= a t <= 2*B i) /\
      exists A, values i W l r A.
have lower W p l (valid : state W p l) := le_trans m1 (aer_excess_state_price valid).
apply: (@aer_excess_band_plan R Q T H N B eps C d v e a ep hp cn dn wide xp ln
  high bands single ve ca ends floor0 (seq X) size state out
  (fun W p l valid => le_trans ler01 (lower W p l valid)) _ init).
move=> i W p l u r iq wp valid bound big top start il ur re lo hi before after.
have [lu ur0] := andP ur.
have lr := le_trans lu (ltW ur0).
have vl := (andP il).1.
have full t (it : l <= t <= r) : path t :=
  introT andP (conj (le_trans vl (andP it).1) (le_trans (andP it).2 re)).
have high0 t (it : l <= t <= r) := le_trans a1 (@floor0 _ (full t it)).
have s1 : 1 <= S i.
  have it := introT andP (conj (lexx l) lr).
  have [one cap0] := @aer_excess_scale_order R Q a0
    (lt_le_trans (ltr0n R 64) a1) ln high (a l) (2*B i)
    (@floor0 _ il) (before l it).
  by rewrite -{1}(real_exponential_zero laws) real_exponential_order;
    exact (mulr_ge0 dn (le_trans ler01 (le_trans one cap0))).
have cg t (it : l <= t <= r) :
    {for t, continuous (fun z : line => (S i* p*Num.sqrt (I z) : line))}.
  apply: cvgM; first exact: cvg_cst.
  exact (@continuous_comp line line line I (@Num.sqrt R) t
    (@ci _ (full _ it)) (@sqrt_continuous R _)).
have uq := aer_excess_state_unique valid.
have size0 := introT andP (conj wp (aer_excess_state_size valid)).
apply: (@aer_excess_attempt R X P Q v a0 M h a I Z f U lists W p l r (S i) C (out i)
  m1 hn s1 cn lr valid cg high0 (fun t it => @zs _ (full t it))
  (fun t it => @un _ (full t it) W uq size0)
  (fun t it => @transport _ (full t it) W uq size0 _ _ s1 (lower W p l valid))).
move=> t it sep.
have [lt0 tr] := andP it.
have [ok supplied] := @cross i iq big top W p l t wp valid bound vl lt0 (le_trans tr re)
  (fun y iy => before _ (introT andP (conj (andP iy).1 (le_trans (andP iy).2 tr)))) sep.
split=> // rt; subst t.
split=> //; exists W,p,l,u,r; split=> //; split=> //; split=> //; split=> //.
split=> //; split=> //; split=> // y iy.
by apply/andP; split; [exact (after _ iy)|apply: before; rewrite (le_trans lu (andP iy).1) (andP iy).2].
Qed.
End ExcessBandPassage.
