(** OpenAI (2026), Lemma 6.3. A common chain length for one band. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy GridEighth GridLength GridBins GridGaps WitnessSize.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridBudget.
Variable R : realType.

Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation pow := (@real_power R).

(** Source for [aer_grid_budget]: blueprint pk:completion
    and eq:pk:packed-witnesses. The number n counts
    strict steps in a chain. The number N counts
    intervals of densities. Both numbers are common
    to all contacts that use this band. *)
Theorem aer_grid_budget (B eps : R) (k d : nat) :
    1 < B -> 0 < eps <= 1/80 ->
    let w := pow B (1/8) in
    let W := pow B (1/3) in
    let L := pow B eps in
    let S := E (W/2) in
    let s := E (W/4) in
    64 <= w -> 2* d%:R <= w -> 4*(k+8)%:R <= w ->
    exists n N : nat, [ /\
      ((d* n)%:R:R) < pow B (1/2)/8, S* L^+10 <= E W,
      L^+(k+8)* s <= S, L^+2* E (-B) < E (-(2* B))/L^+8*(E 1)^+N &
      d%:R*((1-(L^+10)^-1)^+n+N%:R*(E 1/s)) <= E (-w) ].
Proof.
move=> b1 range w W L S s size grids high.
have bp := lt_trans ltr01 b1.
have [logb gap wb root] := aer_grid_eighth b1.
have [big cost] := aer_grid_small_exponent b1 range.
have [n [many len]] := aer_grid_length size grids.
have large : 1 <= 2* B by lra.
have [N /andP[low cap]] := aer_witness_number large.
have wn := le_trans (ler0n R 64) size.
have le : w <= B.
  apply: le_trans _ (le_trans gap wb).
  by rewrite -/w expr2; apply: ler_peMl wn _; exact (le_trans (ler1n R 64) size).
exists n,N; split.
- by rewrite -root.
- exact (aer_grid_jump_factor size gap cost).
- exact (aer_grid_gap_factor size gap big cost high).
- exact (aer_grid_bins (lt_trans ltr01 big) cost le low).
exact (aer_grid_packing_price (aer_grid_loss big wn cost many)
  (aer_grid_retrace_price bp size logb gap cap) grids).
Qed.

(** Source for [aer_grid_working_band]: blueprint
    eq:pk:packed-witnesses. The constants for the ratio
    of scales and the charge are prescribed before the
    lower endpoint B0 of the bands. *)
Theorem aer_grid_working_band (A : R) (k d : nat) :
    exists B0 : R, 1 < B0 /\ forall B, B0 <= B ->
    let w := pow B (1/8) in
    [ /\ 64 <= w, 2* d%:R <= w, 4*(k+8)%:R <= w,
      A <= pow B (1/3) & A <= B/2 ].
Proof.
pose a := Num.max 64 (Num.max (2* d%:R) (Num.max (4*(k+8)%:R) (2* A))).
have [B0 [large all]] := aer_grid_eighth_large a.
exists B0; split=> // B bb w.
have /andP[size /andP[grids /andP[degree c]]] :
    (64 <= w) && ((2* d%:R <= w) && ((4*(k+8)%:R <= w) && (2* A <= w))).
  by have h := all _ bb; rewrite /a !ge_max in h.
have [_ gap wb _] := aer_grid_eighth (lt_le_trans large bb).
have sq := aer_grid_square_large size.
rewrite -/w in gap.
by split=> //; lra.
Qed.
End GridBudget.
