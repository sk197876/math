(** OpenAI (2026), Lemma 7.2. Removal of the radial volume factor. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From OpenAI2026aer Require Import NormalError HorizontalError FailureMoments.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialDivision.
Variable R : realType.

(** Source for [aer_failure_radial_divide]: blueprint eq:ce:limitidentities.
    The same positive real normalises each integral. *)
Lemma aer_failure_radial_divide (m e v A H N W F J dA : R) :
  0 <= m -> 0 < v -> 0 <= H -> 0 <= N -> 0 <= W -> 0 <= J ->
  F^+2 <= W*H -> 2*A <= N+e*v -> N <= F+e*v ->
  2*A-N+W-e*v <= dA -> J-m*H <= 2*N+e*v ->
  @aer_failure_moments R m e (A/v) (H/v) (N/v) (W/v) (dA/v) ((J-m*H)/v).
Proof.
move=> mn vp hn nn wn jn sq signed normal horizontal height.
have vn := ltW vp.
have pos : 0 <= v^-1 by rewrite invr_ge0.
constructor=> //.
- exact (divr_ge0 hn vn).
- exact (divr_ge0 nn vn).
- exact (divr_ge0 wn vn).
- by rewrite mulrA ler_pdivrMr // [leRHS]mulrDl divfK ?gt_eqF.
- exists (F/v); split.
  + by rewrite exprMn [leRHS]mulrACA -expr2; exact (ler_wpM2r (sqr_ge0 _) sq).
  by rewrite ler_pdivrMr // [leRHS]mulrDl divfK ?gt_eqF.
- by rewrite mulrA -mulrBl -mulrDl ler_pdivlMr // [leLHS]mulrBl divfK ?gt_eqF.
apply/andP; split.
- rewrite mulrA mulNr; apply: (ler_wpM2r pos); by rewrite lerDr.
by rewrite [2*_]mulrA ler_pdivrMr // [leRHS]mulrDl divfK ?gt_eqF.
Qed.

(** Source for [aer_failure_radial_small]: blueprint eq:ce:limitidentities.
    A single small number controls the two radii, the height
    allowance and the penalty in the signed estimate. *)
Lemma aer_failure_radial_small (m : nat) (a e C1 C2 C3 C4 : R) :
  0 < a -> 0 < e -> exists u, 0 < u <= 1 /\
  [ /\ C1*u <= e*a^+m, C2*u <= e*a^+m, C3*u <= e*a^+m &
    C4*u <= e*a^+m ].
Proof.
move=> ap ep.
pose M := 1+`|C1|+`|C2|+`|C3|+`|C4|.
have mp : 0 < M.
  rewrite /M; have := normr_ge0 C1; have := normr_ge0 C2.
  by have := normr_ge0 C3; have := normr_ge0 C4; lra.
pose u := Num.min 1 (e*a^+m/M).
have up : 0 < u by rewrite /u lt_min ltr01 divr_gt0 // mulr_gt0 // exprn_gt0.
have pay : M*u <= e*a^+m.
  by rewrite mulrC -ler_pdivlMr // /u ge_min lexx orbT.
have aux (x : R) (xm : `|x| <= M) : x*u <= e*a^+m.
  exact (le_trans (ler_wpM2r (ltW up) (le_trans (ler_norm _) xm)) pay).
exists u; split; first by rewrite up ge_min lexx.
have n1 := normr_ge0 C1; have n2 := normr_ge0 C2.
have n3 := normr_ge0 C3; have n4 := normr_ge0 C4.
split; apply: aux; rewrite /M; lra.
Qed.

(** Source for [aer_failure_radial_volume]: blueprint eq:ce:limitidentities.
    The lower endpoint gives a common bound for the reciprocal
    of the relative volume at every radius in the interval. *)
Lemma aer_failure_radial_volume (m : nat) (a e C u b ell r : R) :
  0 < a -> 0 < e -> 0 < ell -> a* ell <= r -> C*u <= e*a^+m ->
  C*u*(b^+2* ell^+2* ell^+m) <= e*(b^+2* ell^+2)*r^+m.
Proof.
move=> ap ep lp ra small.
have lo := mulr_gt0 ap lp.
have cap := lerXn2r m (ltW lo) (ltW (lt_le_trans lo ra)) ra.
have nn := mulr_ge0 (sqr_ge0 b) (sqr_ge0 ell).
apply: (le_trans (ler_wpM2r (mulr_ge0 nn (ltW (exprn_gt0 m lp))) small)).
apply: le_trans _ (ler_wpM2l (mulr_ge0 (ltW ep) nn) cap).
by rewrite exprMn mulrACA.
Qed.
End FailureRadialDivision.
