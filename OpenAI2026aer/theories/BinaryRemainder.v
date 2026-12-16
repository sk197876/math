(** OpenAI (2026), Lemma 2.7. Approximate a nonnegative test
    bounded by one by successive binary truncations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GeometricPowerBounds NonnegativeSum
  NonnegativeSumNatPrefix NonnegativeSumContinuity ExtendedRealLimitBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BinaryRemainder.
Variable R : realType.

(** Source for [aer_binary_step]: blueprint lt:config,
    eq:lt:multiplier-oscillation. Each step halves the bound
    on the residual weight. *)
Definition aer_binary_step (j : nat) := ((2:R)^+j.+1)^-1.

(** Source for [aer_binary_remainder]: blueprint lt:config.
    Subtract the next power when the remainder allows it. *)
Fixpoint aer_binary_remainder (t : R) (j : nat) : R :=
  if j is i.+1 then
    let r := aer_binary_remainder t i in
    if aer_binary_step i <= r then r-aer_binary_step i else r
  else t.

(** Source for [aer_binary_step_positive]: blueprint lt:config. *)
Lemma aer_binary_step_positive j : 0 < aer_binary_step j.
Proof. by rewrite /aer_binary_step invr_gt0 exprn_gt0 // ltr0n. Qed.

(** Source for [aer_binary_remainder_bound]: blueprint lt:config.
    Both endpoints of the unit interval are allowed. *)
Lemma aer_binary_remainder_bound (t : R) :
  0 <= t <= 1 ->
  forall j, 0 <= aer_binary_remainder t j <= ((2:R)^+j)^-1.
Proof.
move=> unit; elim=> [|j /andP [rn hi]]; first by rewrite /= expr0 invr1.
have twice : ((2:R)^+j)^-1 = aer_binary_step j + aer_binary_step j.
  rewrite /aer_binary_step exprS invfM.
  rewrite -mulr2n -[RHS]mulr_natl.
  by rewrite mulrA mulfV ?mul1r // pnatr_eq0.
rewrite twice in hi; rewrite -/(aer_binary_step j).
rewrite /=; case: (leP (aer_binary_step j) (aer_binary_remainder t j))=> st.
- by rewrite subr_ge0 st lerBlDr.
by rewrite rn ltW.
Qed.
(** Source for [aer_binary_partial_sum]: blueprint lt:config
    and Federer (1969), 2.1.1, p. 52. Express a finite sum
    in terms of its remainder. *)
Lemma aer_binary_partial_sum (t : R) (n : nat) :
  nonnegative_sum [set j | (j < n)%N] (fun j =>
    if aer_binary_step j <= aer_binary_remainder t j then (aer_binary_step j)%:E else 0%E)
  = (t-aer_binary_remainder t n)%:E.
Proof.
elim: n=> [|n ih]; first by rewrite nonnegative_sum_nat_prefix_zero /= subrr.
rewrite nonnegative_sum_nat_prefix_succ.
- rewrite ih /=.
  case: ifP=> //= h; last by rewrite adde0.
  by rewrite -EFinD; congr (_%:E); ring.
move=> j; case: ifP=> // _; by rewrite lee_fin ltW //; exact: aer_binary_step_positive.
Qed.
(** Source for [aer_binary_series]: blueprint lt:config.
    Express the multiplier as a nonnegative series so that
    both sides of the area identity can be summed. *)
Theorem aer_binary_series (t : R) :
  0 <= t <= 1 ->
  nonnegative_sum [set: nat] (fun j =>
    if aer_binary_step j <= aer_binary_remainder t j then (aer_binary_step j)%:E else 0%E)
  = t%:E.
Proof.
move=> unit.
pose f j := if aer_binary_step j <= aer_binary_remainder t j
  then (aer_binary_step j)%:E else 0%E.
pose E n := [set j | (j < n)%N].
have inc i j : (i <= j)%N -> E i `<=` E j by move=> ij k ki; exact: leq_trans ki ij.
have cover j : [set: nat] j -> exists n, E n j by move=> _; exists j.+1; exact: ltnSn.
have lim := nonnegative_sum_increasing_limit f inc (fun i => subsetT (E i)) cover.
have upper : (nonnegative_sum setT f <= t%:E)%E.
  apply: (extended_order_limit_upper_bound lim.2)=> i.
  rewrite /E /f aer_binary_partial_sum lee_fin.
  rewrite lerBlDr lerDl; exact (andP (aer_binary_remainder_bound unit i)).1.
have lower i : ((t-aer_binary_remainder t i)%:E <= nonnegative_sum setT f)%E.
  rewrite -aer_binary_partial_sum; exact: nonnegative_sum_subset (subsetT (E i)).
have nn := nonnegative_sum_nonnegative [set: nat] f.
change (nonnegative_sum setT f = t%:E).
case: (nonnegative_sum setT f) upper lower nn=> [s| |] //=.
rewrite lee_fin=> st low _; congr (_%:E).
case: (ltP s t)=> [lt|ts]; last by apply/eqP; rewrite eq_le st ts.
have pos : 0 < t-s by rewrite subr_gt0.
have [i hi] := geometric_powers_unbounded (t-s)^-1 (ltac:(by rewrite ltr1n) : 1 < (2:R)).
have small : ((2:R)^+i)^-1 < t-s.
  have ep : 0 < (2:R)^+i by rewrite exprn_gt0 // ltr0n.
  have ip : 0 < (t-s)^-1 by rewrite invr_gt0.
  by rewrite -[X in _ < X]invrK (ltf_pV2 ep ip).
have re := le_lt_trans (andP (aer_binary_remainder_bound unit i)).2 small.
by move: (low i); rewrite lee_fin leNgt ltrBrDl addrC -ltrBrDl re.
Qed.
End BinaryRemainder.
