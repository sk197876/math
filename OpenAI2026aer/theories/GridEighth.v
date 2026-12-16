(** OpenAI (2026), Lemma 6.3. Powers of the band parameter. *)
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

Section GridEighth.
Variable R : realType.

Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation pow := (@real_power R).

(** Source for [aer_grid_eighth]: blueprint
    eq:pk:packed-witnesses. Compare the eighth root
    with the logarithm, the cube root and the square
    root. This leaves the same exponent for both terms
    in the packing estimate. *)
Lemma aer_grid_eighth (B : R) :
    1 < B -> let w := pow B (1/8) in
    [ /\ log0 B <= 8* w, w^+2 <= pow B (1/3),
      pow B (1/3) <= B & w^+4 = pow B (1/2) ].
Proof.
move=> b1 w.
have bp := lt_trans ltr01 b1.
have hn : 0 < log0 B.
  by rewrite -(real_exponential_strict_order laws)
    (real_exponential_zero laws) (real_exponential_logarithm laws bp).
have eqn : w = E (log0 B/8) by rewrite /w (real_power_positive_base _ bp)
  mul1r mulrC.
rewrite eqn; split.
- by have := real_exponential_tangent laws (log0 B/8); lra.
- by rewrite (real_power_positive_base _ bp) -real_exponential_natural_multiple
    real_exponential_order; lra.
- by rewrite (real_power_positive_base _ bp)
    -[B in _ <= B](real_exponential_logarithm laws bp) real_exponential_order; lra.
by rewrite (real_power_positive_base _ bp) -real_exponential_natural_multiple;
  congr (E _); field.
Qed.

(** Source for [aer_grid_small_exponent]: blueprint
    eq:pk:reverse-fraction. Allocate at most one eighth
    of the exponent of B to the reciprocal fraction. *)
Lemma aer_grid_small_exponent (B eps : R) :
    1 < B -> 0 < eps <= 1/80 ->
    1 < pow B eps /\ (pow B eps)^+10 <= pow B (1/8).
Proof.
move=> b1 /andP[ep es].
have bp := lt_trans ltr01 b1.
have hp : 0 < log0 B.
  by rewrite -(real_exponential_strict_order laws)
    (real_exponential_zero laws) (real_exponential_logarithm laws bp).
rewrite !(real_power_positive_base _ bp); split.
- by rewrite -{1}(real_exponential_zero laws) (real_exponential_strict_order laws)
    mulr_gt0.
rewrite -real_exponential_natural_multiple real_exponential_order mulrA.
by apply: (ler_wpM2r (ltW hp)); lra.
Qed.

(** Source for [aer_grid_eighth_large]: blueprint pk:completion.
    All fixed constants are chosen before the band. *)
Lemma aer_grid_eighth_large (A : R) :
    exists B0 : R, 1 < B0 /\ forall B, B0 <= B -> A <= pow B (1/8).
Proof.
pose h := Num.max 1 A.
have h1 : 1 <= h by rewrite /h le_max lexx.
have ha : A <= h by rewrite /h le_max lexx orbT.
exists (E (8* h)); split.
- by rewrite -{1}(real_exponential_zero laws) (real_exponential_strict_order laws); lra.
move=> B big.
have bp := lt_le_trans (real_exponential_positive laws _) big.
rewrite (real_power_positive_base _ bp).
apply: le_trans ha _.
apply: le_trans _ (real_exponential_tangent laws _).
by move: big; rewrite -[B in _ <= B](real_exponential_logarithm laws bp)
  real_exponential_order; lra.
Qed.
End GridEighth.
