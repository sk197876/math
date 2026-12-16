(** OpenAI (2026), Lemma 7.1. One coefficient order for the full iteration *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitLevel.
Variables (s : int) (d : nat).
Local Notation level n := (s+(n:nat)%:Z).
Local Notation high := (`|s|+d%:Z+4).

(** Source for [aer_fit_level]: blueprint eq:ce:inverse.
    Every order between the initial and final levels is covered
    by the same coefficient bound. *)
Lemma aer_fit_level n : (n <= d)%N -> `|level n| <= `|s|+d%:Z.
Proof.
move=> nd.
apply: le_trans (ler_normD _ _) _.
have np : (0:int) <= n%:Z by [].
by rewrite (ger0_norm np) lerD2l lez_nat.
Qed.

(** Source for [aer_fit_level_margin]: blueprint eq:ce:inverse.
    Allow two orders below a given level and two derivatives
    on a cut-off. The sign of the level is irrelevant. *)
Lemma aer_fit_level_margin n (i : int) :
  (n <= d)%N -> 0 <= i <= 2 -> `|level n-i|+2 <= high.
Proof.
move=> nd /andP[ip hi].
apply: le_trans (lerD (ler_normD _ _) (le_refl _)) _.
rewrite normrN (ger0_norm ip).
apply: le_trans (lerD (lerD (aer_fit_level nd) hi) (le_refl _)) _.
by rewrite -addrA.
Qed.

(** Source for [aer_fit_level_full]: blueprint eq:ce:inverse.
    Record the three orders used in the commutator identities. *)
Lemma aer_fit_level_full n :
  (n <= d)%N ->
  [ /\ `|level n|+2 <= high, `|level n-1|+2 <= high & `|level n-2|+2 <= high ].
Proof.
move=> nd.
have z : 0 <= (0:int) <= 2 by [].
have o : 0 <= (1:int) <= 2 by [].
have p : 0 <= (2:int) <= 2 by [].
split.
- by have := aer_fit_level_margin nd z; rewrite subr0.
- exact (aer_fit_level_margin nd o).
exact (aer_fit_level_margin nd p).
Qed.

(** Source for [aer_fit_start_margin]: blueprint eq:ce:inverse.
    In particular the initial order is permitted even if no
    regularity improvement is requested. *)
Lemma aer_fit_start_margin :
  [ /\ `|s|+2 <= high, `|s-1|+2 <= high & `|s-2|+2 <= high ].
Proof. by have := aer_fit_level_full (leq0n d); rewrite addr0. Qed.
Variable T : int.
Hypotheses (bottom : `|s|+2 <= T) (top : level d-2 <= T).

(** Source for [aer_fit_initial_coefficients]: blueprint eq:ce:inverse.
    At the starting level take two spare orders, irrespective
    of the sign of that level. *)
Lemma aer_fit_initial_coefficients :
  [ /\ `|s| <= T, `|s-1| <= T & `|s-2| <= T ].
Proof.
split.
- by apply: le_trans _ bottom; rewrite lerDl.
- apply: le_trans (ler_normD _ _) _.
  rewrite normrN normr1; apply: le_trans _ bottom.
  by rewrite lerD2l.
apply: le_trans (ler_normD _ _) _.
have pp : (0:int) <= 2 by [].
by rewrite normrN (ger0_norm pp).
Qed.

(** Source for [aer_fit_level_between]: blueprint eq:ce:inverse.
    A coefficient of order T acts at all orders between the
    first and last equations. *)
Lemma aer_fit_level_between (t : int) :
  s-2 <= t -> t <= level d-2 -> `|t| <= T.
Proof.
move=> lo hi; rewrite ler_norml; apply/andP; split; last exact (le_trans hi top).
have [_ _ low] := aer_fit_initial_coefficients.
apply: le_trans _ lo; by move: low; rewrite ler_norml=> /andP[].
Qed.

(** Source for [aer_fit_level_gain]: blueprint eq:ce:inverse.
    Inverting a second-order equation needs the coefficients
    only up to the final solution order minus two. *)
Lemma aer_fit_level_gain n :
  (n < d)%N -> `|level n-1| <= T /\ `|level n-2| <= T.
Proof.
move=> nd.
have lo : s-2 <= level n-2 by rewrite lerD2r lerDl.
have mid : level n-2 <= level n-1 by rewrite lerD2l lerN2.
have next : level n.+1 = level n+1 by rewrite -addrA [n%:Z+1]addrC.
have same : level n-1 = level n.+1-2 by rewrite next -[RHS]addrA.
have hi : level n-1 <= level d-2 by rewrite same lerD2r lerD2l lez_nat.
exact (conj (aer_fit_level_between (le_trans lo mid) hi)
  (aer_fit_level_between lo (le_trans mid hi))).
Qed.

(** Source for [aer_fit_level_previous]: blueprint eq:ce:inverse.
    The second commutator is evaluated one step earlier.
    Thus its multiplier needs no higher order. *)
Lemma aer_fit_level_previous n :
  n = 0%N \/ (n.+1 < d)%N -> `|level n| <= T.
Proof.
case=> [->|nd].
- rewrite addr0; by have [] := aer_fit_initial_coefficients.
have next : level n.+1 = level n+1 by rewrite -addrA [n%:Z+1]addrC.
by have [le _] := aer_fit_level_gain nd; rewrite next addrK in le.
Qed.
End FitLevel.
