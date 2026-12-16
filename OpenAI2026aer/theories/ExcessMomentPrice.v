(** OpenAI (2026), Section 5.3. Reduction of the moment error. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import ExcessGeometricTotal ExcessIntegralError
  ExcessHeightBudget ExcessMomentRate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessMomentPrice.
Variable R : realType.
Local Notation exp := (@RealExponential.exponential R).
Variables (m n P : nat) (a g : R).
Local Notation K := (@aer_excess_geometric_constant R n).
Local Notation q := (exp (g*a/2)).
Local Notation d0 := (exp (-(g*a))).
Local Notation e := ((a^+(P+3))^-1).
Local Notation C := (15+2*a^+2+12*n%:R+m%:R).
Local Notation H := (17+12*n%:R+m%:R).

(** Source for [aer_excess_moment_payment]: blueprint
    eq:ex:moment-derivative and eq:ex:radial-bound.
    Two powers pay for the Gaussian body, the third for
    the fixed constants. *)
Lemma aer_excess_moment_payment (A : R) :
    1 <= a -> 0 <= A -> H*A <= a -> C*e*A <= (a^+P)^-1.
Proof.
move=> a1 an big.
have ap := lt_le_trans ltr01 a1.
have sp := exprn_ege1 2 a1.
have c0 := addr_ge0 (addr_ge0 (ler0n R 15) (mulr_ge0 (ler0n R 12)
  (ler0n R n))) (ler0n R m).
have cap : C <= H*a^+2.
  have le := ler_peMr c0 sp.
  have id : H*a^+2 = (15+12*n%:R+m%:R)*a^+2+2*a^+2 by ring.
  by rewrite id; lra.
have paid : C*A <= a^+3.
  apply: (le_trans (ler_wpM2r an cap)).
  rewrite mulrAC [a^+3]exprS.
  exact (ler_wpM2r (sqr_ge0 a) big).
rewrite mulrAC.
have inv : 0 <= e by rewrite invr_ge0; exact (exprn_ge0 _ (ltW ap)).
apply: (le_trans (ler_wpM2r inv paid)).
by rewrite [a^+(P+3)]exprD invfM mulrCA divff ?mulr1 ?lt0r_neq0 ?exprn_gt0.
Qed.

Variables (I A B d c U E D G Y T : R).
Local Notation price := (@aer_excess_height_error R m n B d c U E D G Y T).

(** Source for [aer_excess_moment_price]: blueprint
    eq:ex:moment-derivative and eq:ex:radial-bound.
    This estimate applies at every point where the
    moment is bounded by the exponential allowance. *)
Theorem aer_excess_moment_price :
    1 <= a -> H*A <= a -> 1 <= q -> 0 <= e -> e <= 1 ->
    d0*q <= e -> 0 <= I -> 0 <= B -> 0 <= d -> 0 <= c ->
    K*B <= d0 -> d <= d0 -> c <= e -> U <= q*I ->
    [ /\ 1 <= A, E <= (2+a^+2)*(A*I), D <= A*I,
      G <= e*(A*I) & Y <= e*(A*I) /\ T <= e*(A*I) ] ->
    price <= (a^+P)^-1*I.
Proof.
move=> a1 big q1 en e1 eqn ip bn dn cn kb dd ce uq cap.
have qn := le_trans ler01 q1.
have f := @aer_excess_height_budget R m n a e q I A B d c U E D G Y T
  en e1 q1 ip bn dn cn (le_trans (ler_wpM2r qn kb) eqn)
  (le_trans (ler_wpM2r qn dd) eqn) ce uq cap.
have [a0 _ _ _ _] := cap.
exact (le_trans f (ler_wpM2r ip (@aer_excess_moment_payment A a1
  (le_trans ler01 a0) big))).
Qed.
End ExcessMomentPrice.
