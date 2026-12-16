(** OpenAI (2026), Lemma 7.2. Powers of the two radii in the error terms. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From OpenAI2026aer Require Import NormalError HorizontalError FailureMoments.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialScale.
Variable R : realType.

(** Source for [aer_failure_radial_multiply]: blueprint eq:ce:limitidentities.
    The two factors have different units, with the small
    dimensionless parameter in the first factor. *)
Lemma aer_failure_radial_multiply (c x u A y W : R) :
  0 <= x -> 0 <= y -> x <= c*u -> y <= A*W -> x*y <= c*A*(u*W).
Proof.
move=> xn yn xx yy; rewrite [leRHS]mulrACA.
exact (ler_pM xn yn xx yy).
Qed.

(** Source for [aer_failure_radial_root]: blueprint eq:ce:limitidentities.
    The sum of the two moments suffices in the remainder of
    the radial test. *)
Lemma aer_failure_radial_root (x y : R) :
  0 <= x -> 0 <= y -> Num.sqrt (x*y) <= x+y.
Proof.
move=> xn yn.
rewrite -[leRHS](ger0_norm (addr_ge0 xn yn)) -sqrtr_sqr.
apply: ler_wsqrtr.
rewrite expr2.
have xx : x <= x+y by rewrite lerDl.
have yy : y <= x+y by rewrite lerDr.
exact (ler_pM xn yn xx yy).
Qed.

Variables (m : nat) (A V a u b ell r d : R).
Local Notation S := (b^+2* ell^+m).
Local Notation W := (b^+2* ell^+2* ell^+m).
Hypotheses (an : 0 <= A) (vn : 0 <= V) (ap : 0 < a)
  (up : 0 < u <= 1) (ep : 0 < ell <= u)
  (rr : a* ell <= r <= ell) (dd : 0 <= d <= u).

(** Source for [aer_failure_radial_scale]: blueprint eq:ce:limitidentities.
    The height is already of order ell squared. A factor r
    squared restores the same scale for the tilt. *)
Theorem aer_failure_radial_scale :
  [ /\ 0 < r <= u, r^+2 <= u, d^+2 <= u,
    [ /\ 0 <= W, r^+2*(A*b^+2* ell^+m) <= A*W &
      r^+4*(A*b^+2* ell^+m) <= A*(u*W) ] &
    [ /\ r^+2*(V*W) <= V*(u*W) &
      (r^+2/a)*(u*b^+2* ell^+m) <= a^-1*(u*W) ] ].
Proof.
have [lp cap] := andP ep.
have [rp re] := andP rr.
have pos := lt_le_trans (mulr_gt0 ap lp) rp.
have ru := le_trans re cap.
have u1 := (andP up).2.
have r2 : r^+2 <= u.
  rewrite expr2; exact (le_trans (ler_piMl (ltW pos) (le_trans ru u1)) ru).
have d2 : d^+2 <= u.
  rewrite expr2; have [dn du] := andP dd.
  exact (le_trans (ler_piMl dn (le_trans du u1)) du).
have sn := mulr_ge0 (sqr_ge0 b) (ltW (exprn_gt0 m lp)).
have wn := mulr_ge0 (mulr_ge0 (sqr_ge0 b) (sqr_ge0 ell)) (ltW (exprn_gt0 m lp)).
have e2 := lerXn2r 2 (ltW pos) (ltW lp) re.
have aux (x : R) (xn : 0 <= x) : r^+2*(x*b^+2* ell^+m) <= x*W.
  have le := ler_wpM2r (mulr_ge0 xn sn) e2.
  have eqn : x*W = ell^+2*(x*S) by ring.
  by rewrite eqn -mulrA.
have small := aux A an.
have large : r^+4*(A*b^+2* ell^+m) <= A*(u*W).
  have four : r^+4 = r^+2*r^+2 by ring.
  rewrite four -mulrA [A*(u*W)]mulrCA.
  exact (ler_pM (sqr_ge0 _) (mulr_ge0 (sqr_ge0 _)
    (mulr_ge0 (mulr_ge0 an (sqr_ge0 b)) (ltW (exprn_gt0 m lp)))) r2 small).
split=> //; first by rewrite pos ru.
split.
- rewrite [leRHS]mulrCA.
  exact (ler_wpM2r (mulr_ge0 vn wn) r2).
rewrite [r^+2/a]mulrC -[leLHS]mulrA.
have ai : 0 <= a^-1 by rewrite invr_ge0 ltW.
exact (ler_wpM2l ai (aux u (ltW (andP up).1))).
Qed.
End FailureRadialScale.
