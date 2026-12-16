(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The estimate for replacing the radial stress by the radial
    component of the tilt. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction.
From OpenAI2026aer Require Import IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StressReplacement.
Variable R : realType.

(** Source for [aer_radial_cross_bound]: blueprint in:frequency,
    eq:in:radialreplacement. The two summands in the upper bound
    for G give separate contributions. *)
Lemma aer_radial_cross_bound (R0 E H G C D J M : R) :
  0 <= R0 -> 0 <= E -> 0 <= H -> 0 <= C -> 0 <= D -> 1 <= J ->
  G <= H+D^+2*(J*(E+R0)) -> M^+2 <= R0*(C^+2*G) ->
  `|M| <= C*Num.sqrt (R0*H) + C*D*J*(E+R0).
Proof.
move=> r0 e0 h0 c0 d0 j1 le sq.
have j0 := le_trans ler01 j1.
have s0 := addr_ge0 e0 r0.
have x0 := mulr_ge0 j0 s0.
have big : R0 <= J*(E+R0).
  apply: (@le_trans _ _ (E+R0)); first by rewrite lerDr.
  by rewrite -[leLHS]mul1r ler_wpM2r.
have cross := ler_wpM2r x0 big.
have prod := ler_wpM2l (mulr_ge0 (sqr_ge0 C) (sqr_ge0 D)) cross.
have bd := ler_wpM2l r0 (ler_wpM2l (sqr_ge0 C) le).
have pair := mulr_ge0 r0 h0.
have main := mulr_ge0 c0 (sqrtr_ge0 (R0*H)).
have err := mulr_ge0 (mulr_ge0 (mulr_ge0 c0 d0) j0) s0.
rewrite -(ler_sqr (normr_ge0 _) (addr_ge0 main err)) -normrX (ger0_norm (sqr_ge0 M)).
apply: (le_trans sq); apply: (le_trans bd).
rewrite sqrrD exprMn sqr_sqrtr //.
have sign := mulr_ge0 (mulr_ge0 (ler0n R 2) main) err.
by rewrite !expr2 in prod *; nra.
Qed.
(** Source for [aer_second_moment_error]: blueprint in:new-variables,
    eq:in:weightcomparison. *)
Lemma aer_second_moment_error (p : nat) (R0 E H G d : R) :
  0 <= R0 -> 0 <= E ->
  G <= H+d^+2*(2 * p%:R*E+4*R0) ->
  G <= H+d^+2*((2 * p%:R+4)*(E+R0)).
Proof.
move=> r0 e0 le; apply: (le_trans le).
rewrite lerD2l ler_wpM2l ?sqr_ge0 // mulrDr.
by apply: lerD; [rewrite ler_wpM2r // lerDl ler0n|rewrite ler_wpM2r // lerDr mulr_ge0 ?ler0n].
Qed.

(** Source for [aer_stress_weight]: blueprint in:frequency,
    eq:in:radialreplacement. *)
Lemma aer_stress_weight (w t b z j r C : R) :
  0 <= w -> 0 <= t -> 0 <= b -> 0 <= z -> (w <> 0 -> t <= r^+2) ->
  (j-b)^+2 <= b * (C^+2*z) ->
  (w * t*j - w * t*b)^+2 <= (w * t*b) * ((C*r)^+2*(w*z)).
Proof.
move=> w0 t0 b0 z0 upper diff.
case: (eqVneq w 0)=> [->|nz].
- by rewrite !mul0r subrr expr0n.
have bound := upper (elimT negP nz \o introT eqP).
rewrite -mulrBr exprMn.
apply: (le_trans (ler_wpM2l (sqr_ge0 _) diff)).
have pos := mulr_ge0 (mulr_ge0 (sqr_ge0 w) t0)
  (mulr_ge0 b0 (mulr_ge0 (sqr_ge0 C) z0)).
apply: (le_trans _ (le_trans (ler_wpM2l pos bound) _));
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation ae := (measure_almost_everywhere mu).

(** Source for [aer_stress_integral]: blueprint in:frequency,
    eq:in:radialreplacement. The pointwise bound on the difference
    is squared before applying Cauchy–Schwarz. *)
Theorem aer_stress_integral (w t b z j : X -> R) (r C R0 G W : R) :
  ae [set x | 0 <= w x /\ 0 <= t x /\ 0 <= b x /\ 0 <= z x /\
    (w x <> 0 -> t x <= r^+2) /\ (j x-b x)^+2 <= b x*(C^+2*z x)] ->
  int (fun x => w x * t x*b x) R0 ->
  int (fun x => w x*z x) G ->
  int (fun x => w x * t x*j x) W ->
  0 <= R0 /\ (W-R0)^+2 <= R0*((C*r)^+2*G).
Proof.
move=> pt ri gi wi.
have di := real_total_integral_subtract mm wi ri.
have ci := real_total_integral_scale mm ((C*r)^+2) gi.
suff h : [ /\ 0 <= R0, 0 <= (C*r)^+2*G, (W-R0)^+2 <= R0*((C*r)^+2*G) &
    `|W-R0| <= Num.sqrt (R0*((C*r)^+2*G)) ] by case: h.
apply: (aer_integral_cauchy mm ri di ci).
apply: (measure_almost_everywhere_mono mm _ pt)=> x [wx [tx [bx [zx [bound diff]]]]].
split; first exact (mulr_ge0 (mulr_ge0 wx tx) bx).
split; first exact (mulr_ge0 (sqr_ge0 _) (mulr_ge0 wx zx)).
exact: (aer_stress_weight wx tx bx zx bound diff).
Qed.
End StressReplacement.
