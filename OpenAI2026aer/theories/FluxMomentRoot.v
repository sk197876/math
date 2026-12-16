(** OpenAI (2026), Lemma 6.2. Normalisation of the local moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy DilationRoot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxMomentRoot.
Variable R : realType.

Local Notation pow := (@real_power R).

(** Source for [aer_flux_moment_root]: blueprint eq:lt:config-moment
    and eq:pk:moment-dilation. The coefficient C in the
    estimate of the normalised root need not be positive. *)
Lemma aer_flux_moment_root (w p r C d : R) (m : nat) :
    0 <= w -> 0 < p -> 0 < r ->
    pow ((r^+m)^-1* w) p^-1 <= C* r* Num.sqrt d ->
    0 <= C* r* Num.sqrt d /\ w <= pow (C* r* Num.sqrt d) p* r^+m.
Proof.
move=> wn pp rp root.
have vp := exprn_gt0 m rp.
have iv : 0 < (r^+m)^-1 by rewrite invr_gt0.
have yn := mulr_ge0 (ltW iv) wn.
have estimate := aer_moment_power yn pp root.
split; first exact (le_trans (real_power_nonnegative _ _) root).
by move: estimate; rewrite [(_)^-1* w]mulrC ler_pdivrMr.
Qed.

(** Source for [aer_flux_entry_coefficient]: blueprint
    eq:pk:moment-dilation. One further power absorbs the
    factor two in the bound for each entry. *)
Lemma aer_flux_entry_coefficient (L z : R) (l a : nat) :
    2 <= L -> 0 <= z -> (l+5 <= a)%N ->
    2*(L^+(l+4)* z) <= L^+a* z.
Proof.
move=> size zn order.
have l1 := le_trans (ler1n R 2) size.
rewrite mulrA.
apply: (ler_wpM2r zn).
apply: le_trans _ (ler_weXn2l l1 order).
rewrite (addnS l 4) (exprS L (l+4)).
exact (ler_wpM2r (exprn_ge0 _ (le_trans ler01 l1)) size).
Qed.

(** Source for [aer_flux_volume_coefficient]: blueprint
    eq:pk:moment-dilation. The upper bound for the
    Gaussian uses only the first power of L. *)
Lemma aer_flux_volume_coefficient (L V : R) (l a : nat) :
    8 <= L -> 0 < V -> (l+5 <= a)%N ->
    8 <= L^+a /\ L/V <= L^+a/V.
Proof.
move=> size vp order.
have weak : (1 <= a)%N := leq_trans (leq_trans (isT : (1 <= 5)%N) (leq_addl l 5)) order.
have upper := ler_weXn2l (le_trans (ler1n R 8) size) weak.
rewrite expr1 in upper.
split; first exact (le_trans size upper).
have ni : 0 <= V^-1 by rewrite invr_ge0 (ltW vp).
exact (ler_wpM2r ni upper).
Qed.
End FluxMomentRoot.
