(** OpenAI (2026), Lemma 2.7. A finite list for a fibre
    with prescribed total density. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.
From OpenAI2026aer Require Import ListEnumeration.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FibreEntries.
Variables (R : realType) (X : choiceType) (B : set X) (d : X -> \bar R).

(** Source for [aer_weighted_count]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The density is counted at
    each point of the fibre. *)
Definition aer_weighted_count (w : X -> R) :=
  nonnegative_sum B (fun x => ((w x)%:E * d x)%E).

(** Source for [aer_fibre_entries]: blueprint lt:new-working-chart
    and lt:config. Retain the points of the fibre until the
    choice of the normal coordinates and the test. *)
Record aer_fibre_entries (Q : nat) (a : 'I_Q -> X) : Prop := {
  aer_entry_in : forall j, B (a j);
  aer_entry_covers : forall x, B x -> exists j, a j = x;
  aer_entry_sum : forall w : X -> R, (forall x, 0 <= w x) ->
    aer_weighted_count w = (\sum_j w (a j))%:E
}.

(** Source for [aer_fibre_entries_exist]: blueprint lt:jacobian
    and lt:config. The lower bound one on the density gives
    finiteness of the fibre before one enumerates its copies. *)
Theorem aer_fibre_entries_exist (Q : nat) :
  (forall x, B x -> exists q : nat, (0 < q)%N /\ d x = (q%:R)%:E) ->
  nonnegative_sum B d = (Q%:R)%:E ->
  exists a : 'I_Q -> X, aer_fibre_entries a.
Proof.
move=> vals total.
have pick x : exists q : nat, B x -> (0 < q)%N /\ d x = (q%:R)%:E.
  case: (pselect (B x))=> bx; last by exists 0%N.
  by have [q eq] := vals x bx; exists q.
have [q eq] := choice pick.
have finite : finite_set B.
  have hi : (nonnegative_sum B d < +oo)%E by rewrite total ltry.
  have sub : B `<=` [set x | (1 <= d x)%E].
    move=> x bx; have [qp e] := eq x bx.
    by rewrite /= e lee_fin ler1n.
  by have := nonnegative_sum_threshold_finite ltr01 hi; rewrite (setIidl sub).
have sum : (\sum_(x <- fset_set B) q x)%N = Q.
  have change : nonnegative_sum B d =
      nonnegative_sum B (fun x => (q x)%:R%:E) :=
    nonnegative_sum_ext (fun x bx => (eq x bx).2).
  rewrite change -{1}(fset_setK finite) nonnegative_sum_finite in total;
    last by move=> x _; rewrite lee_fin ler0n.
  rewrite sumEFin -natr_sum in total.
  by apply/eqP; rewrite -(@eqr_nat R); apply/eqP; exact: EFin_inj total.
have [a [inside covers formula]] := aer_list_enumeration R finite
  (fun x bx => (eq x bx).1) sum.
exists a; constructor=> // w wn.
have change : aer_weighted_count w =
    nonnegative_sum B (fun x => ((q x)%:R*w x)%:E).
  apply: nonnegative_sum_ext=> x bx.
  by rewrite (eq x bx).2 -EFinM mulrC.
rewrite change formula -{1}(fset_setK finite) nonnegative_sum_finite.
- by rewrite sumEFin.
by move=> x _; rewrite lee_fin; exact: mulr_ge0 (ler0n R _) (wn _).
Qed.
(** Source for [aer_weighted_count_bound]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The bound also applies to a
    fibre of infinite count. *)
Lemma aer_weighted_count_bound (w : X -> R) :
  (forall x, B x -> (0 <= d x)%E) -> (forall x, w x <= 1) ->
  (0 <= aer_weighted_count w <= nonnegative_sum B d)%E.
Proof.
move=> dn hi; apply/andP; split; first exact: nonnegative_sum_nonnegative.
apply: nonnegative_sum_mono=> x bx.
have wl : ((w x)%:E <= 1)%E by rewrite lee_fin.
by have := lee_wpmul2r (dn x bx) wl; rewrite mul1e.
Qed.
End FibreEntries.
