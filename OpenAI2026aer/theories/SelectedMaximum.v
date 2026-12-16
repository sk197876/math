(** OpenAI (2026), Propositions 8.3 and 8.4.
    A lower bound for the ratio of heights on selected radii. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives PuncturedRealLinearLimits
  ScalarAbsoluteValueCurve RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  InwardErrors InwardPointwise InwardBootstrap InwardDoubling InwardRadii.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SelectedMaximum.
Variable R : realType.
Local Notation L := (@RealExponential.logarithm R).
Variables m C c a l : R.
Variables A H N w v h eta : R -> R.
Hypothesis inward : aer_inward_estimates m C c a A H N w v h eta.

(** Source for [aer_selected_maximum]: blueprint in:finish,
    eq:in:heightlower and eq:in:selectedenergy. On radii for
    which the quotient of the tilt energy by the height is
    bounded, the ratio of heights cannot tend to zero. *)
Theorem aer_selected_maximum :
  0 < l < 1 ->
  (forall M e, 0 < e -> exists d, 0 < d /\ forall r, 0 < r <= d ->
    N (-L r) <= M -> H (-L (l*r)) <= e*H (-L r)) -> False.
Proof.
move=> l01 small.
have [r0 [_ [r00 [_ [_ comparison]]]]] := aer_inward_doubling inward.
have [u [U [u0 [_ lower]]]] := comparison l l01.
have [r [M [_ [limit bounded]]]] := aer_selected_radii inward.
have [d [dp upper]] := small M _ (divr_gt0 u0 (ltr0n R 2)).
have cutoff : 0 < Num.min r0 d by rewrite lt_min r00 dp.
have [j tail] := limit _ cutoff.
have high := tail j (leqnn _).
rewrite lt_min in high; move: high=> /andP[jr jd].
have [/andP[pos small0] [_ normal]] := bounded j.
have test x (hx : r j < x) : 0 < r j <= x by rewrite pos ltW.
have lo := (andP (lower _ (test _ jr))).1.
have hi := upper _ (test _ jd) normal.
rewrite (aer_inward_radius _ pos) in small0.
have height := aer_inward_height inward small0.
have impossible := le_trans lo hi.
rewrite ler_pM2r // in impossible.
by lra.
Qed.

End SelectedMaximum.
