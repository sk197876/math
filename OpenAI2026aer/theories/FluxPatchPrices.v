(** OpenAI (2026), Lemma 6.2. The prices in the physical chart. *)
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

Section FluxPatchPrices.
Variable R : realType.

Variables (L z w u v : R).
Hypotheses (l1 : 1 <= L) (zp : 0 < z) (wp : 0 < w)
  (u1 : 1 <= u) (vp : 0 < v) (sub : v <= u* w).
Variable m : nat.
Local Notation A := ((2:R)^+m).

(** Source for [aer_flux_patch_error]: blueprint eq:pk:moment-dilation.
    The price of a change of height is estimated in the
    physical coordinates. The factor w cancels. *)
Lemma aer_flux_patch_error (C : R) (i : nat) :
    (2 <= i)%N -> 6* `|C|* A* u <= L ->
    6/w*(C* v* Num.sqrt (A*(L* z^+2))) <= L^+i* z.
Proof.
move=> big price.
have lp := lt_le_trans ltr01 l1.
have up := lt_le_trans ltr01 u1.
have a1 : 1 <= A := ler_weXn2l (ler1n R 2) (leq0n m).
have t1 := ler_pM ler01 ler01 a1 l1.
rewrite mul1r in t1.
have nn := le_trans ler01 t1.
have root : Num.sqrt (A*(L* z^+2)) <= A* L* z.
  rewrite mulrA (@sqrtrM R _ _ nn) sqrtr_sqr (ger0_norm (ltW zp)).
  apply: (ler_wpM2r (ltW zp)).
  have sq : A* L <= (A* L)^+2 by rewrite expr2; exact (ler_peMl nn t1).
  by have := ler_wsqrtr sq; rewrite sqrtr_sqr (ger0_norm nn).
have coeff := mulr_ge0 (normr_ge0 C) (ltW vp).
have dp := divr_gt0 (ltr0n R 6) wp.
have cap : C* v <= `|C|*(u* w) :=
  le_trans (ler_wpM2r (ltW vp) (ler_norm C)) (ler_wpM2l (normr_ge0 _) sub).
have size := mulr_ge0 (normr_ge0 C) (ltW (mulr_gt0 up wp)).
apply: (le_trans (ler_wpM2l (ltW dp)
  (le_trans (ler_wpM2r (sqrtr_ge0 _) cap) (ler_wpM2l size root)))).
have eqn : 6/w*(`|C|*(u* w)*(A* L* z)) = 6* `|C|* A* u* L* z.
  by field; rewrite gt_eqF.
rewrite eqn; apply: (ler_wpM2r (ltW zp)).
apply: le_trans _ (ler_weXn2l l1 big).
by rewrite expr2; exact (ler_wpM2r (ltW lp) price).
Qed.

(** Source for [aer_flux_patch_prices]: blueprint eq:pk:moment-dilation.
    The chart mass and the volume are charged in units
    of the m-th power of the physical scale. *)
Lemma aer_flux_patch_prices (e c : R) (i : nat) :
    e <= 1 -> 0 <= c -> (1 <= i)%N ->
    (1+c)* u^+m <= L ->
    v^+m <= L^+i* w^+m /\
    e*(u* w)^+m+c* v^+m <= L^+i* w^+m.
Proof.
move=> e1 cn ip price.
have up := lt_le_trans ltr01 u1.
have nn := ltW (exprn_gt0 m (mulr_gt0 up wp)).
have cmp := lerXn2r m (ltW vp) (ltW (mulr_gt0 up wp)) sub.
have high : (1+c)*(u* w)^+m <= L^+i* w^+m.
  rewrite exprMn mulrA; apply: (ler_wpM2r (ltW (exprn_gt0 m wp))).
  by apply: (le_trans price); have := ler_weXn2l l1 ip; rewrite expr1.
split; apply: le_trans high.
- apply: (le_trans cmp); apply: (ler_peMl nn); by rewrite lerDl.
rewrite mulrDl; apply: lerD; [exact (ler_wpM2r nn e1) | exact (ler_wpM2l cn cmp)].
Qed.
End FluxPatchPrices.
