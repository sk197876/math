(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The undifferentiated part of the horizontal test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction.
From OpenAI2026aer Require Import ScaledVariation WeightComparison NormalError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HorizontalError.
Variables (R : realType) (m : nat) (k : R).

(** Source for [aer_horizontal_constant]: blueprint in:frequency,
    after eq:in:horizontalidentity. *)
Definition aer_horizontal_constant :=
  1/2+2 * m%:R*k^+3+3*Num.sqrt (m%:R : R)*k^+2.
Local Notation C := aer_horizontal_constant.

(** Source for [aer_horizontal_constant_nonnegative]: blueprint
    in:frequency, after eq:in:horizontalidentity. *)
Lemma aer_horizontal_constant_nonnegative : 0 <= k -> 0 <= C.
Proof.
move=> k0; rewrite /aer_horizontal_constant.
by rewrite !addr_ge0 ?divr_ge0 ?mulr_ge0 ?ler0n ?exprn_ge0 ?sqrtr_ge0 //.
Qed.

(** Source for [aer_horizontal_lower_order]: blueprint in:frequency,
    estimate of the remainder of the unweighted lift. Apply
    Young's inequality to the product of the length of the field
    with the square root of the tilt and the height. *)
Lemma aer_horizontal_lower_order (z e h f w r : R) :
  0 <= k -> 0 <= z -> 0 <= e -> 0 <= h -> 0 <= f -> f <= r -> r <= 1 ->
  z^+2+h^+2 <= w ->
  (h*z+2 * m%:R*k^+3*z^+2+6*Num.sqrt (m%:R : R)*k^+2*Num.sqrt e*z)*f <=
  C*(r^+2*e+w).
Proof.
move=> k0 z0 e0 h0 f0 fr r1 high.
have r0 := le_trans f0 fr.
have low := @aer_variation_lower_order R m k z (f^+2*e) h w k0
  (mulr_ge0 (sqr_ge0 f) e0) high.
rewrite (@sqrtrM R _ _ (sqr_ge0 f)) sqrtr_sqr (ger0_norm f0) in low.
have t0 : 0 <= 2 * m%:R*k^+3*z^+2.
  by rewrite !mulr_ge0 ?ler0n ?exprn_ge0.
have term := addr_ge0 (mulr_ge0 h0 z0) t0.
have small : (h*z+2 * m%:R*k^+3*z^+2)*f <= h*z+2 * m%:R*k^+3*z^+2.
  by rewrite -[leRHS]mulr1 ler_wpM2l //; exact: le_trans fr r1.
have last := ler_wpM2l (aer_horizontal_constant_nonnegative k0)
  (lerD (ler_wpM2r e0 (lerXn2r 2 f0 r0 fr)) (lexx w)).
apply: (le_trans _ (le_trans low last)).
rewrite mulrDl; apply: lerD=> //.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
(** Source for [aer_horizontal_tilt_coefficient]: blueprint in:frequency,
    after eq:in:horizontalidentity. Here B bounds the horizontal
    derivative and the quotient of its error by r squared. *)
Definition aer_horizontal_tilt_coefficient (B d r : R) :=
  4*k*B*d*r + (C+B)*r^+2.

(** Source for [aer_horizontal_error]: blueprint in:frequency,
    eq:in:horizontalidentity. Include the difference of the
    horizontal derivative from the tangent projection. *)
Theorem aer_horizontal_error (z e h f w r g B d b j v : R) :
  0 <= k -> 0 <= z -> 0 <= e -> 0 <= h -> 0 <= f -> f <= r -> r <= 1 ->
  0 <= g -> g <= B -> z <= d*r -> z^+2+h^+2 <= w ->
  `|v-b-j| <= aer_variation_bound m k z e g h f ->
  `|b-e| <= B*r^+2*e ->
  `|j-(v-e)| <= C*w + aer_horizontal_tilt_coefficient B d r * e.
Proof.
move=> k0 z0 e0 h0 f0 fr r1 g0 gb zd high lift tilt.
have lo := aer_horizontal_lower_order k0 z0 e0 h0 f0 fr r1 high.
have hi := ler_pM (mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 4) k0) z0) e0) g0
  (ler_wpM2r e0 (ler_wpM2l (mulr_ge0 (ler0n R 4) k0) zd)) gb.
have eqn : j-(v-e) = -((v-b-j)+(b-e)) by ring.
rewrite eqn normrN; apply: (le_trans (ler_normD _ _)).
apply: (le_trans (lerD (le_trans lift (lerD hi lo)) tilt)).
by rewrite /aer_horizontal_tilt_coefficient le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_weighted_horizontal_error]: blueprint in:frequency,
    eq:in:horizontalidentity. The error carries the weight phi
    throughout. *)
Lemma aer_weighted_horizontal_error (w e j v f r D : R) :
  0 <= f -> (f <> 0 -> `|j-(v-e)| <= C*w+D*e) ->
  `|r^+2*(f*j)-(r^+2*(f*v)-r^+2*(f*e))| <= C*(r^+2*(f*w))+D*(r^+2*(f*e)).
Proof.
move=> f0 le; case: (eqVneq f 0)=> [->|nz].
- by rewrite !mul0r !mulr0 !subrr normr0 addr0.
have err := le (elimT negP nz \o introT eqP).
rewrite -!mulrBr normrM (ger0_norm (sqr_ge0 r)) normrM (ger0_norm f0).
apply: (le_trans (ler_wpM2l (sqr_ge0 r) (ler_wpM2l f0 err))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End HorizontalError.
