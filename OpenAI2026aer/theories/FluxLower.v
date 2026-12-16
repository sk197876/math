(** OpenAI (2026), Lemma 6.2. Normalised mass on the remaining set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy FluxPrice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxLower.
Variable R : realType.

(** Source for [aer_flux_lower]: blueprint eq:pk:flux-lower,
    eq:pk:bad-flux and eq:pk:reverse-fraction. The term g is
    the normalised mass on the part left after excluding
    the cubes of high density. *)
Theorem aer_flux_lower (L d u f v w z g : R) :
    16 <= L -> 0 < d -> d/L <= f ->
    u <= L^+2* d -> v <= L* d -> w <= d/L^+8 ->
    z <= d/L^+8+L^+3* g ->
    f <= (4*(2* L^+3))^-1* u+(4*(2* L^+2))^-1* v+
      2* L^+2* w+2* L^+3* z ->
    d/L^+8 <= g.
Proof.
move=> size dp low ub vb wb zb upper.
have lp := lt_le_trans (ltr0n R 16) size.
have nn i := mulr_ge0 (ler0n R 2) (exprn_ge0 i (ltW lp)).
have small i (le : (i <= 6)%N) := aer_flux_discount size dp le.
have bulk := aer_flux_bulk_price lp ub vb.
have bad := le_trans (ler_wpM2l (nn 2%N) wb) (small 2%N (ltac:(by []))).
rewrite leNgt; apply/negP=> few.
have tail := ler_wpM2l (nn 3%N) zb.
have id : 2* L^+3*(L^+3* g) = 2* L^+6* g.
  by ring.
rewrite mulrDr id in tail.
have last0 := ler_wpM2l (nn 6%N) (ltW few).
have last := le_trans last0 (small 6%N (ltac:(by []))).
have cap := le_trans tail (lerD (small 3%N (ltac:(by []))) last).
have sum := le_trans low (le_trans upper (lerD (lerD bulk bad) cap)).
by have := divr_gt0 dp lp; lra.
Qed.

(** Source for [aer_flux_fraction]: blueprint eq:pk:reverse-fraction.
    Use the bound on the mass of the full cube to express
    the lower estimate as a fraction of that mass. *)
Lemma aer_flux_fraction (L d V g J : R) :
    16 <= L -> 0 < V -> J <= L^+2* d* V -> d/L^+8 <= g/V ->
    (L^+10)^-1* J <= g.
Proof.
move=> size vp cap low.
have lp := lt_le_trans (ltr0n R 16) size.
have nonneg : 0 <= (L^+10)^-1 by rewrite invr_ge0; exact (exprn_ge0 10 (ltW lp)).
apply: (le_trans (ler_wpM2l nonneg cap)).
rewrite ler_pdivlMr // in low.
have id : (L^+10)^-1*(L^+2* d* V) = d/L^+8* V.
  field; exact (lt0r_neq0 lp).
by rewrite id.
Qed.
End FluxLower.
