(** OpenAI (2026), Section 6. A threshold independent of the contact. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy FluxWindow FluxWindowRange SignedExcessRates ExcessParameters ExcessStartRates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridThreshold.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).

Variables (T F : R).
Local Notation rho := (@aer_excess_roof R T F).

(** Source for [aer_grid_roof]: blueprint eq:pk:threshold-payment.
    The whole enlarged threshold ball lies in the
    coordinate domain. *)
Lemma aer_grid_roof (A : R) :
    4 <= log0 T -> 4 <= F -> A <= F -> A* rho <= 1.
Proof.
move=> tp fp af.
have wide : A <= E (8* F+2* log0 T).
  by have := real_exponential_tangent laws (8* F+2* log0 T); lra.
by rewrite /aer_excess_roof real_exponential_negative_inverse ler_pdivrMr
  ?(real_exponential_positive laws) // mul1r.
Qed.

(** Source for [aer_grid_power_room]: blueprint eq:pk:all-contact-bound.
    Use the same lower bound on F for all the bands. *)
Lemma aer_grid_power_room :
    4 <= F -> [ /\ 16 <= F^+2, F <= F^+2 & F <= 2* F^+3 ].
Proof.
move=> f4.
have f1 := le_trans (ler1n R 4) f4.
have fn := le_trans ler01 f1.
have high := lerXn2r 2 (ler0n R 4) fn f4.
rewrite expr2 -natrM in high.
have p2 := ler_peMl fn f1.
rewrite -expr2 in p2.
have p3 := ler_weXn2l f1 (isT : (2 <= 3)%N).
by split=> //; lra.
Qed.

End GridThreshold.

Section GridThresholdUniform.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).

(** Source for [aer_grid_threshold]: blueprint ex:new-band-spacing
    and eq:pk:all-contact-bound. Include the coefficient
    for the mass left after discarding boundary contacts. *)
Theorem aer_grid_threshold (m q k : nat) (A G price b L2 : R) :
    (0 < q)%N ->
    exists T1, 1 < T1 /\ forall t, T1 <= t ->
    let f := @aer_signed_rate R q t in
    let r := @aer_excess_roof R t f in
    let w := 2* f^+3 in
    [ /\ 1 < t, log0 t <= f, 4 <= f, 16 <= f^+2 & b <= f ] /\
    [ /\ A* r <= 1, price* q%:R <= f, 64 <= w, 2* G <= w & 4*(k+8)%:R <= w ] /\
    log0 L2 <= f^+2 /\
    (4+(16*1)^+m)* E (-(2* f))* E (-t) < E (-f)* E (-t).
Proof.
move=> qp.
pose u := Num.max (Num.max 64 b) (Num.max A (price* q%:R)).
pose v := Num.max (Num.max (2* G) (4*(k+8)%:R)) (Num.max (log0 L2) (4+(16*1)^+m)).
have [h [h1 ready]] := @aer_excess_parameters_large R q (Num.max u v) qp.
exists h; split=> // t large f r w.
have [first high low room _] := ready _ large.
rewrite /u /v !ge_max in room.
move/andP: room=> [/andP[/andP[size bf] /andP[af cost]] /andP[/andP[grid fee] /andP[budget rest]]].
have f4 := le_trans high low.
have [square up long] := @aer_grid_power_room R f f4.
split; first by split.
split.
- split=> //.
  + exact (@aer_grid_roof R t f A high f4 af).
  + exact (le_trans size long).
  + exact (le_trans grid long).
  exact (le_trans fee long).
split; first exact (le_trans budget up).
exact (@aer_excess_reserved_mass R t f _ rest).
Qed.
End GridThresholdUniform.
