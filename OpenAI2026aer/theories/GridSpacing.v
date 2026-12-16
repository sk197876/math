(** OpenAI (2026), Section 6. A common threshold for the bands. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy FluxWindow FluxWindowRange SignedExcessRates BandChoice GridLevels.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridSpacing.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).

Variables (q : nat) (T c eps b L0 : R) (B : nat -> R).
Local Notation F := (@aer_signed_rate R q.+1 T).
Local Notation w := (2* F^+3).

(** Source for [aer_grid_spacing]: blueprint ex:new-band-spacing
    and eq:pk:all-contact-bound. The index zero denotes
    the first band. The last index is one less than the
    multiplicity. *)
Lemma aer_grid_spacing :
    2 <= F -> b <= F -> log0 L0 <= F^+2 ->
    aer_band_spacing q T c eps B ->
    forall i, (i <= q)%N ->
    [ /\ 1 < B i, w <= pow (B i) (1/8), F^+2+log0 L0 <= B i/2,
      b <= B i & B i <= T ].
Proof.
move=> f2 bf lf [start rate last levels _] i iq.
have [big enough low high] := @aer_grid_levels R F B q T (log0 L0)
  f2 lf start rate last levels i iq.
have one := le_trans (ler1n R 2) f2.
have bound := ler_peMl (le_trans ler01 one) one.
rewrite -expr2 in bound.
have inc := @aer_grid_level_order R B q levels 0%N i (leq0n _) iq.
by split=> //; lra.
Qed.
End GridSpacing.
