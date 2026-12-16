(** OpenAI (2026), Lemma 7.1. Comparison of the three base coordinates *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities Hom.
From OpenAI2026aer Require Import FitRingSquare.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitCellScale.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Variables (D ell : R) (y : E).
Local Notation h r x := (r^-1 *: (x-y)).
Local Notation t := (D*ell).
Local Notation rho := (D^-1).
Hypotheses (dp : 0 < D) (ep : 0 < ell).


(** Source for [aer_fit_cell_norm]: blueprint ce:fit.
    The norm in the new coordinates is divided by the
    positive length scale. *)
Lemma aer_fit_cell_norm u x : 0 < u -> N (h u x) = N (x-y)/u.
Proof.
move=> up; have ip : 0 <= u^-1 by rewrite invr_ge0 ltW.
by rewrite inner_normZ (ger0_norm ip) mulrC.
Qed.

(** Source for [aer_fit_cell_position]: blueprint ce:fit.
    The current point is recovered from the period
    coordinate, and multiplication by the fixed factor
    gives the coordinate used for the physical tests. *)
Lemma aer_fit_cell_position x :
  y+t *: h t x = x /\ D *: h t x = h ell x.
Proof.
have pos := mulr_gt0 dp ep; split.
- by rewrite scalerA mulfV ?(gt_eqF pos) // scale1r addrC subrK.
by rewrite scalerA invfM mulrA mulfV ?(gt_eqF dp) // mul1r.
Qed.

(** Source for [aer_fit_cell_radius]: blueprint ce:fit.
    A physical radius becomes a fixed fraction of the
    period independently of the current level. *)
Lemma aer_fit_cell_radius x a :
  (N (h t x) <= a*rho) = (N (x-y) <= a*ell).
Proof.
have tp := mulr_gt0 dp ep.
by rewrite (aer_fit_cell_norm _ tp) ler_pdivrMr // !mulrA mulfVK ?(gt_eqF dp).
Qed.

(** Source for [aer_fit_cell_next]: blueprint ce:fit.
    The test at half the radius uses twice the current
    coordinate. *)
Lemma aer_fit_cell_next x :
  (N (h (ell/2) x) <= 148) = (N (x-y) <= 74*ell).
Proof.
have hp : 0 < ell/2 by rewrite divr_gt0.
have ratio : 148*(ell/2) = 74*ell :> R.
  apply: (mulIf (lt0r_neq0 (ltac:(by []) : 0 < (2:R)))).
  rewrite -mulrA mulfVK ?(gt_eqF (ltr0n R 2)) //.
  ring.
by rewrite (aer_fit_cell_norm _ hp) ler_pdivrMr // ratio.
Qed.

(** Source for [aer_fit_cell_margin]: blueprint ce:fit.
    The two physical tests are supported strictly inside
    the boundary of the restricted cylinder. *)
Lemma aer_fit_cell_margin x :
  118*ell < N (x-y) <= 120*ell ->
  148 < N (h (ell/2) x) /\ 116*rho <= N (h t x) <= 120*rho.
Proof.
move=> /andP[lo hi]; split.
- rewrite ltNge aer_fit_cell_next -ltNge.
  exact (le_lt_trans (ltac:(by rewrite ler_pM2r // ler_nat) : 74*ell <= 118*ell) lo).
rewrite aer_fit_cell_radius hi andbT.
have rp : 0 < rho by rewrite invr_gt0.
apply: le_trans (ltac:(by rewrite ler_pM2r // ler_nat) : 116*rho <= 118*rho) _.
rewrite leNgt; apply/negP=> smaller.
have le : N (x-y) <= 118*ell by rewrite -aer_fit_cell_radius ltW.
by rewrite ltNge le in lo.
Qed.

Variables (chi c : E -> R) (dc : E -> Hom E R^o) (K : R).
Hypothesis wt : @aer_fit_ring_test R m rho chi c dc K.

(** Source for [aer_fit_cell_plateau]: blueprint ce:fit.
    The mass tests and the localised Fourier multiplier
    use the plateau of the same cutoff. *)
Lemma aer_fit_cell_plateau x :
  N (x-y) <= 114*ell -> chi (h t x) = 1 /\ c (h t x) = 1.
Proof.
move=> le.
have small : N (h t x) <= 114*rho by rewrite aer_fit_cell_radius.
have eqn := aer_fit_ring_one wt (or_introl small).
split=> //.
rewrite (aer_fit_ring_square wt _) in eqn.
have zero := (andP (aer_fit_ring_range wt (h t x))).1.
move/eqP: eqn; rewrite sqrf_eq1; case/orP=> /eqP eqn //.
by rewrite eqn in zero; lra.
Qed.
End FitCellScale.
