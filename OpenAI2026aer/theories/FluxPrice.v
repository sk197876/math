(** OpenAI (2026), Lemma 6.2. Coefficients in the flux estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxPrice.
Variable R : realType.

(** Source for [aer_flux_discount]: blueprint eq:pk:bad-flux
    and eq:pk:reverse-fraction. Write L for the small
    positive power of the band parameter. *)
Lemma aer_flux_discount (L d : R) (i : nat) :
    16 <= L -> 0 < d -> (i <= 6)%N ->
    2* L^+i*(d/L^+8) <= d/L/8.
Proof.
move=> size dp low.
have lp := lt_le_trans (ltr0n R 16) size.
have le := ler_weXn2l (le_trans (ler1n R 16) size) low.
have pos := divr_gt0 dp (exprn_gt0 8 lp).
apply: (le_trans (ler_wpM2r (ltW pos) (ler_wpM2l (ler0n R 2) le))).
have eqn : 2* L^+6*(d/L^+8) = d/L*(2/L).
  rewrite !exprS expr0; field; exact (lt0r_neq0 lp).
rewrite eqn; apply: (ler_wpM2l (ltW (divr_gt0 dp lp))).
by rewrite ler_pdivrMr //; move: size; lra.
Qed.

(** Source for [aer_flux_bulk_price]: blueprint eq:pk:flux-moments.
    Use the bound for the full second moment on the multiplier
    and the bound for the full weighted tilt. *)
Lemma aer_flux_bulk_price (L d u v : R) :
    0 < L -> u <= L^+2* d -> v <= L* d ->
    (4*(2* L^+3))^-1* u+(4*(2* L^+2))^-1* v <= d/L/8+d/L/8.
Proof.
move=> lp ub vb.
have pos i : 0 <= (4*(2* L^+i))^-1.
  by rewrite invr_ge0; exact (ltW (mulr_gt0 (ltr0n R 4)
    (mulr_gt0 (ltr0n R 2) (exprn_gt0 i lp)))).
apply: lerD.
- apply: le_trans (ler_wpM2l (pos 3%N) ub) _.
  have id : (4*(2* L^+3))^-1*(L^+2* d) = d/L/8.
    rewrite !exprS expr0; field; exact (lt0r_neq0 lp).
  by rewrite id.
apply: le_trans (ler_wpM2l (pos 2%N) vb) _.
have id : (4*(2* L^+2))^-1*(L* d) = d/L/8.
  rewrite !exprS expr0; field; exact (lt0r_neq0 lp).
by rewrite id.
Qed.
End FluxPrice.
