(** OpenAI (2026), proof of Proposition 4.3.
    Identify the count on a separated group by a majority argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GroupInteger.
Variable R : realType.

(** Source for [aer_contact_group_integer]: blueprint
    ct:separated, before eq:ct:group-budget. A selected count
    with error less than half the reference volume agrees
    with any count on a majority set, without a measurability
    hypothesis on either exception. *)
Theorem aer_contact_group_integer (X : choiceType) (mu : set X -> \bar R)
    (A B : set X) (count : X -> \bar R) (q k : nat) (d low high e v : R) :
    is_measure mu -> A `<=` B -> d <= 1/2 -> 0 < v -> 2*e < low ->
    ((low*v)%:E <= mu A <= (high*v)%:E)%E ->
    (mu (A `&` [set x | count x <> (q%:R)%:E]) <= d%:E * mu A)%E ->
    (mu (B `&` [set x | count x <> (k%:R)%:E]) <= (e*v)%:E)%E ->
    k = q.
Proof.
move=> mm sub small vp gap /andP[lo hi] first second.
case: (eqVneq k q)=> // /eqP ne; exfalso.
have cover : A `<=` (A `&` [set x | count x <> (q%:R)%:E]) `|`
    (B `&` [set x | count x <> (k%:R)%:E]).
  move=> x ax; case: (pselect (count x = (q%:R)%:E))=> eq; last by left.
  right; split; first exact (sub _ ax).
  move=> eq0; apply: ne; apply/eqP; rewrite -(@eqr_nat R).
  by apply/eqP; exact (EFin_inj (etrans (esym eq0) eq)).
have clash := le_trans (measure_binary_cover mm cover) (leeD first second).
have nn := measure_nonnegative mm A.
have fin : mu A \is a fin_num.
  by rewrite (ge0_fin_numE nn); exact (le_lt_trans hi (ltry _)).
have le := ler_wpM2r (fine_ge0 nn) small.
rewrite -[mu A](fineK fin) -EFinM -EFinD lee_fin in clash.
rewrite -[mu A](fineK fin) lee_fin in lo.
have gt : 2*e*v < low*v by rewrite ltr_pM2r.
by rewrite -mulrA in gt; lra.
Qed.

(** Source for [aer_contact_group_threshold]: blueprint
    eq:ct:small-envelope. It suffices to make the error
    on a cell less than half its lower volume bound. *)
Lemma aer_contact_group_threshold (m : nat) (A L t0 low : R) :
    0 < A -> 0 <= L -> 0 < t0 -> 0 < low ->
    exists d, 0 < d /\ forall e, 0 <= e <= d ->
      e <= t0 /\ 2*(5^+m*(A*(2*(L*e)))) < low.
Proof.
move=> ap ln tp lp.
pose C := 2*(5^+m*(A*(2*L))).
have cn : 0 <= C := mulr_ge0 (ler0n R 2)
  (mulr_ge0 (exprn_ge0 m (ler0n R 5))
    (mulr_ge0 (ltW ap) (mulr_ge0 (ler0n R 2) ln))).
have dp : 0 < 1+C by lra.
exists (Num.min t0 (low/(1+C))); split; first by rewrite lt_min tp divr_gt0.
move=> e; rewrite le_min=> /andP[en /andP[et le]]; split=> //.
have price : e*(1+C) <= low by move: le; rewrite ler_pdivlMr.
have eqn : 2*(5^+m*(A*(2*(L*e)))) = C*e by rewrite /C; ring.
rewrite eqn.
case: (eqVneq e 0)=> [->|nz]; first by rewrite mulr0.
have ep : 0 < e by rewrite lt_neqAle eq_sym nz.
by rewrite mulrDr mulr1 [e*C]mulrC in price; lra.
Qed.
End GroupInteger.
