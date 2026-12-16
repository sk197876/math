(** OpenAI (2026), Lemma 2.7. Sum the errors along a branch
    which may stop after finitely many steps. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerHalfNatural RealPowerExponentOrder
  RealExponentialUP RealExponentialSealed RealExponentialLaws GeometricPowerBounds.
From OpenAI2026aer Require Import DescentScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DescentBranch.
(** Source for [aer_branch_constant]: blueprint lt:config,
    eq:lt:config-sup. E pays for the last step on a finite
    branch. The geometric series pays for the matches. *)
Definition aer_branch_constant (R : realType) (a K E : R) :=
  E + 2*K/(1-a).

Variables (R : realType) (b s a K L E : R).
Variables (w : nat -> R) (node : nat -> R -> Prop).
Local Notation r := (aer_scale_radius b s).
Hypotheses (b1 : 1 < b) (sp : 0 < s) (a1 : a < 1)
  (kn : 0 <= K) (ln : 0 <= L) (en : 0 <= E)
  (wn : forall i, 0 <= w i) (decay : forall i, w i.+1 = a * w i).
Local Notation H := (aer_branch_constant a K E).

(** Source for [aer_branch_constant_bounds]: blueprint lt:config,
    eq:lt:config-sup. Keep a single constant for all generations. *)
Lemma aer_branch_constant_bounds :
  [ /\ 0 <= H, E <= H & H*a + (K + K*a) <= H ].
Proof.
have pos : 0 < 1-a by rewrite subr_gt0.
have pn : 0 <= 2*K/(1-a) := divr_ge0 (mulr_ge0 (ler0n R 2) kn) (ltW pos).
split; first exact (addr_ge0 en pn).
- exact (ler_wpDr pn (lexx _)).
have le := ler_piMr kn (ltW a1).
rewrite -lerBrDl -[X in _ <= X - _]mulr1 -mulrBr.
rewrite /aer_branch_constant mulrDl divfK ?gt_eqF //.
apply: (ler_wpDl (mulr_ge0 en (ltW pos))).
by rewrite mulr_natl mulr2n lerD2l.
Qed.

Hypotheses (local : forall i z, node i z -> z <= L * r i)
  (step : forall i z, node i z ->
    z <= E * w i \/ exists y, node i.+1 y /\ z <= y + K*(w i + w i.+1)).

(** Source for [aer_branch_finite]: blueprint lt:config,
    eq:lt:increment-sup. At depth n replace the remaining
    distance by the bound on all support points. *)
Lemma aer_branch_finite n i z :
  node i z -> z <= H * w i + L * r (n+i)%N.
Proof.
have [hn eh high] := aer_branch_constant_bounds.
have rn j : 0 <= L * r j.
  apply: mulr_ge0=> //; exact (ltW (divr_gt0 sp (exprn_gt0 j (lt_trans ltr01 b1)))).
elim: n i z=> [|n ih] i z nz.
- rewrite add0n; exact (ler_wpDl (mulr_ge0 hn (wn i)) (local nz)).
case: (step nz)=> [last|[y [ny le]]].
- exact (le_trans last (ler_wpDr (rn _) (ler_wpM2r (wn i) eh))).
have next := ih _ _ ny.
apply: (le_trans le); apply: (le_trans (lerD next (lexx _))).
rewrite addSn addnS decay.
have cmp := ler_wpM2r (wn i) high.
rewrite mulrDl [(K + K*a) * w i]mulrDl -[H*a*_]mulrA -[K*a*_]mulrA in cmp.
by rewrite addrAC lerD2r mulrDr.
Qed.

(** Source for [aer_branch_bound]: blueprint lt:config,
    eq:lt:config-sup. The same proof includes an infinite
    branch without choosing an infinite sequence of lists. *)
Theorem aer_branch_bound z : node 0%N z -> z <= H*w 0%N.
Proof.
move=> nz; apply/negP=> /negP; rewrite -ltNge=> large.
have ep : 0 < z-H*w 0%N by rewrite subr_gt0.
have [i hi] := aer_scale_small s L b1 ep.
have lim := aer_branch_finite i nz.
by rewrite addn0 in lim; rewrite ltrBrDl ltNge lim in hi.
Qed.
End DescentBranch.
