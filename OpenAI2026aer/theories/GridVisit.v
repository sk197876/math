(** OpenAI (2026), Lemma 6.3. The cube supplied by a witness. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  CoveringFamilyUP MetricClosedBalls.
From OpenAI2026aer Require Import IntegralCauchy FluxControlled FluxMarked FluxPacking GridGrowth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridVisit.
Variable R : realType.

Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Variables (X : metricType R) (J : countType) (T : finType).
Variables (Q : T -> J -> set X) (d : T -> J -> R) (mu : set X -> \bar R).
Variables (L B H : R) (k : nat) (x : X).
Local Notation marked t := (@aer_flux_marked X J (Q t) R setT (d t) mu
  L (E (-(2* B))) (E (-B)) k).
Local Notation controlled t := (@aer_flux_controlled X J (Q t) R setT (d t) mu).
Local Notation cb := (@metric_closed_ball R X).

(** Source for [aer_grid_visit]: blueprint eq:pk:cube-range
    and eq:pk:reverse-fraction. The witness has level a,
    the density scale is exp(-a) and the threshold for
    the excluded descendants is L to the power k times
    the density scale. *)
Definition aer_grid_visit (r a : R) t j :=
  [ /\ B <= a <= 2* B, cb x r `<=` Q t j, Q t j `<=` cb x (H* r) &
    controlled t j (E (-a)) (L^+k* E (-a)) L ].

(** Source for [aer_grid_visit_marked]: blueprint pk:completion. *)
Lemma aer_grid_visit_marked r a t j :
    aer_grid_visit r a t j -> marked t j.
Proof.
move=> [/andP[lo hi] _ _ paid].
exists (E (-a)); split=> //.
by rewrite !real_exponential_order !lerN2 lo hi.
Qed.

(** Source for [aer_grid_visit_nested]: blueprint pk:completion.
    Compare the enclosing ball of the smaller cube with
    the inscribed ball of the larger one. *)
Lemma aer_grid_visit_nested (S W C M u v a b : R) t i j :
    0 < L -> 0 <= S -> 0 <= M -> 0 < C ->
    C* H <= W -> S* L^+10 <= E W -> u <= v ->
    W <= b-a -> `|b-a| <= C* `|v-u| ->
    aer_grid_visit (M* E u) a t i -> aer_grid_visit (M* E v) b t j ->
    Q t i `<=` Q t j /\ S* d t j <= d t i.
Proof.
move=> lp sn mn cp size cost uv gap speed [_ _ outi p1] [_ inj _ p2].
have grow := aer_grid_scale_growth cp size uv gap speed.
have inc : H*(M* E u) <= M* E v by rewrite mulrCA; exact (ler_wpM2l mn grow).
split.
- by move=> y hy; exact (inj y (le_trans (outi _ hy) inc)).
exact (@aer_flux_jump X J (Q t) R setT (d t) mu L S i j _ _ _ _
  lp sn p1 p2 (aer_grid_density_growth cost gap)).
Qed.
End GridVisit.
