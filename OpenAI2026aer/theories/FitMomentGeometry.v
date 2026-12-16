(** OpenAI (2026), Lemma 7.1. Radii of two intersecting fitting cells *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities Hom.
From OpenAI2026aer Require Import FitRingSquare.
From OpenAI2026aer Require Import FitCellScale FitDyadicAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMomentGeometry.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Variables (x y : E) (r t : R).
Hypotheses (tp : 0 < t) (lo : t <= r) (hi : r <= 2*t) (near : N (x-y) <= r).


(** Source for [aer_fit_pair_region]: blueprint eq:ce:overlap.
    The union of the two cylinders lies in a fixed ball
    in the second coordinate system. *)
Lemma aer_fit_pair_region z :
  N (z-x) <= 120*r \/ N (z-y) <= 120*t -> N (z-y) <= 242*t.
Proof.
case=> [first|second].
- have tri := inner_norm_triangle (@euclidean_inner_productP R m) (z-x) (x-y).
  rewrite addrA subrK in tri.
  apply: le_trans tri _; apply: le_trans (lerD first near) _.
  have eqn : 120*r+r = 121*r by rewrite -[r in _+r]mul1r -mulrDl natr1.
  rewrite eqn.
  have c : 0 <= (121:R) by rewrite ler0n.
  apply: le_trans (ler_wpM2l c hi) _.
  by rewrite mulrA -natrM.
by apply: le_trans second _; rewrite ler_pM2r // ler_nat.
Qed.

(** Source for [aer_fit_pair_inside]: blueprint eq:ce:overlap.
    The inner test of the second fit stays in the
    plateau of both fits. *)
Lemma aer_fit_pair_inside z :
  N (z-y) <= 60*t -> N (z-x) <= 61*r.
Proof.
move=> second.
have tri := inner_norm_triangle (@euclidean_inner_productP R m) (z-y) (y-x).
rewrite addrA subrK -[y-x]opprB inner_normN in tri.
have c : 0 <= (60:R) by rewrite ler0n.
apply: le_trans tri _; apply: le_trans (lerD (le_trans second (ler_wpM2l c lo)) near) _.
by rewrite -[r in _+r]mul1r -mulrDl natr1.
Qed.

(** Source for [aer_fit_pair_cell]: blueprint eq:ce:overlap.
    The overlap in the partition of unity is well inside
    the smaller fitting ball. *)
Lemma aer_fit_pair_cell z : N (z-x) <= r -> N (z-y) <= 4*t.
Proof.
move=> first.
have tri := inner_norm_triangle (@euclidean_inner_productP R m) (z-x) (x-y).
rewrite addrA subrK in tri.
apply: le_trans tri _; apply: le_trans (lerD (le_trans first hi) (le_trans near hi)) _.
by rewrite -mulrDl -natrD.
Qed.

Variables (D d : R).
Hypotheses (dp : 0 < D) (ratio : r = d*t) (cases : d = 1 \/ d = 2).
Local Notation first z := ((D*r)^-1 *: (z-x)).
Local Notation second z := ((D*t)^-1 *: (z-y)).
Local Notation shift := ((D*t)^-1 *: (x-y)).

(** Source for [aer_fit_pair_units]: blueprint eq:ce:overlap.
    The power in the change of moment includes one factor
    for the height as well as the dimension of the base. *)
Lemma aer_fit_pair_units :
  (D*t)^-1 = d*(D*r)^-1 /\
  d^+m.+1*((D*r)^+m)^-1 = ((D*t)^+m)^-1*d.
Proof.
have pos : 0 < d by case: cases=> -> //.
have eqn : D*r = d*(D*t) by rewrite ratio mulrCA.
split.
- by rewrite eqn [in RHS]invfM mulrA mulfV ?(gt_eqF pos) // mul1r.
have nz := lt0r_neq0 (exprn_gt0 m pos).
by rewrite eqn exprMn invfM exprSr [d^+m*d]mulrC -!mulrA
  [d^+m*(_*_)]mulrA (mulfV nz) mul1r mulrC.
Qed.

(** Source for [aer_fit_pair_change]: blueprint eq:ce:overlap.
    In the second base coordinates there is just a
    translation or a translation followed by doubling. *)
Lemma aer_fit_pair_change (X : Type) (base : X -> E) :
  @aer_fit_pair_coordinates R m X (fun z => first (base z))
    (fun z => second (base z)) shift.
Proof.
have eqn z : second z = shift+d *: first z.
  rewrite scalerA -aer_fit_pair_units.1 -scalerDr.
  by rewrite [(x-y)+(z-x)]addrC [(z-x)+(x-y)]addrA subrK.
case: cases=> same.
- by left=> z; rewrite eqn same scale1r.
by right=> z; rewrite eqn same scaler_nat mulr2n.
Qed.
End FitMomentGeometry.
