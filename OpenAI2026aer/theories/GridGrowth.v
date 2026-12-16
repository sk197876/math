(** OpenAI (2026), Lemma 6.2. Separation of the radii and of the densities. *)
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

Section GridGrowth.
Variable R : realType.

Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_grid_scale_growth]: blueprint pk:completion
    and eq:pk:level-spacing. The Lipschitz bound for the
    level gives a lower bound for elapsed logarithmic
    time. Use the tangent to the exponential at zero. *)
Lemma aer_grid_scale_growth (C A W a b u v : R) :
    0 < C -> C* A <= W -> u <= v -> W <= b-a ->
    `|b-a| <= C* `|v-u| -> A* E u <= E v.
Proof.
move=> cp size uv gap speed.
have vu : 0 <= v-u by rewrite subr_ge0.
rewrite (ger0_norm vu) in speed.
have le : A <= v-u.
  rewrite -(ler_pM2l cp).
  exact (le_trans size (le_trans gap (le_trans (ler_norm _) speed))).
have one := real_exponential_tangent laws (v-u).
have cmp : A <= E (v-u) by lra.
by apply: le_trans (ler_wpM2r (ltW (real_exponential_positive laws u)) cmp) _;
  rewrite -(real_exponential_add laws) subrK.
Qed.

(** Source for [aer_grid_density_growth]: blueprint pk:completion
    and eq:pk:cube-range. Deduct the ten powers of L needed
    to compare two densities before using the level gap. *)
Lemma aer_grid_density_growth (W S L a b : R) :
    S* L^+10 <= E W -> W <= b-a -> S* L^+10* E (-b) <= E (-a).
Proof.
move=> cost gap.
apply: le_trans (ler_wpM2r (ltW (real_exponential_positive laws (-b))) cost) _.
by rewrite -(real_exponential_add laws) real_exponential_order; lra.
Qed.

(** Source for [aer_grid_start]: blueprint pk:completion.
    A fixed multiple of the first radius fits in every
    witness ball. The parameter R0 in the covering is
    at least one. *)
Lemma aer_grid_start (C A R0 B u w a b : R) :
    0 < C -> 1 <= R0 -> C* A <= B/2 -> u <= w ->
    a <= B/2 -> B <= b -> `|b-a| <= C* `|w-u| ->
    A* E u <= R0* E w.
Proof.
move=> cp big size uw start edge speed.
apply: le_trans (aer_grid_scale_growth cp size uw _ speed) _; first by lra.
exact (ler_peMl (ltW (real_exponential_positive laws w)) big).
Qed.
End GridGrowth.
