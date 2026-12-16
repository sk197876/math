(** OpenAI (2026), Lemma 6.2. Absorbing the polynomial losses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy FluxWindow FluxWindowRange.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxAllowance.
Variable R : realType.

Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Variables (A C : R) (n j : nat).
Local Notation M L := (@aer_flux_window R L).

(** Source for [aer_flux_allowance]: blueprint pk:reverse.
    The integer n bounds the polynomial losses from
    enlarging the ball. The integer j gives the density
    threshold for the descendants that must be removed. *)
Record aer_flux_allowance (B L : R) : Prop := {
  aer_flux_price_range : 16 <= L <= B;
  aer_flux_price_log : 1 <= Lg L;
  aer_flux_price_radius : 1 <= M L;
  aer_flux_price_product : forall (u c : R) (i : nat),
    0 <= u <= A* M L -> c <= C -> (i <= n)%N -> c* u^+i <= L;
  aer_flux_price_density : forall a, B <= a -> E (-a) <= (L^+j)^-1
}.

(** Source for [aer_flux_allowance_start]: blueprint
    eq:pk:cube-range through eq:pk:bad-mass. The constants
    A and C and the two integers are independent of
    the positive exponent eps. *)
Theorem aer_flux_allowance_start (eps : R) :
    1 <= A -> 1 <= C -> 0 < eps <= 1 ->
    exists b, 1 < b /\ forall B, b <= B -> aer_flux_allowance B (pow B eps).
Proof.
move=> a1 c1 ep.
have ap := lt_le_trans ltr01 a1.
have cp := lt_le_trans ltr01 c1.
have [b [b1 law]] := @aer_flux_window_range R (C* A) (Num.max 16 (E 1))
  eps n.+1 j (mulr_gt0 cp ap) ep isT.
exists b; split=> // B low.
have [/andP[l1 up] cap big price tiny] := law B low.
move: cap; rewrite ge_max=> /andP[size logl].
pose L := pow B eps.
have lp : 0 < L := lt_trans ltr01 l1.
have mn := le_trans ler01 big.
have start : 1 <= A* M L := le_trans big (ler_peMl mn a1).
constructor=> //.
- by rewrite size up.
- by rewrite -real_exponential_order (real_exponential_logarithm laws lp).
move=> u c i /andP[un ua] cc short.
have i1 := leq_trans short (leqnSn n).
have full := ler_weXn2l start i1.
have cmp := le_trans (lerXn2r i un (le_trans un ua) ua) full.
apply: le_trans _ price.
rewrite -mulrA exprMn.
apply: le_trans (ler_wpM2r (exprn_ge0 i un) cc) _.
apply: ler_pM (ltW cp) (exprn_ge0 _ un) _ cmp.
by have := ler_weXn2l c1 (isT : (1 <= n.+1)%N); rewrite expr1.
Qed.
End FluxAllowance.
