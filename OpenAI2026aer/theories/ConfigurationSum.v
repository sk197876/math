(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    Summation over the finite cover of the inner ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity MeasureUP MeasureBasic MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  LatticeL1ApproximationLaws RealTotalCharacteristicBounds CardinalProductCounterexample.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationSum.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Local Notation int f b := (is_measure_integral mu (real_total_integrand f) b%:E).

(** Source for [aer_integral_finite_sum]: blueprint in:finish,
    eq:in:highermoment. Add the integrals of the extended distance
    functions, counting overlaps. *)
Lemma aer_integral_finite_sum (n : nat) (f : 'I_n -> X -> R) (a : 'I_n -> R) :
  (forall i, int (f i) (a i)) ->
  int (fun x => \sum_(i < n) f i x) (\sum_(i < n) a i).
Proof.
elim: n f a => [|n ih] f a integrals.
- rewrite big_ord0.
  have empty : (fun x => \sum_(i < 0) f i x) = (fun _ => 0) by apply: funext=> x; rewrite big_ord0.
  rewrite empty; exact (real_total_zero_integral mm).
rewrite big_ord_recl.
have eqn : (fun x => \sum_(i < n.+1) f i x) =
    (fun x => f ord0 x + \sum_(i < n) f (lift ord0 i) x).
  by apply: funext=> x; rewrite big_ord_recl.
rewrite eqn.
exact (real_total_integral_add mm (integrals ord0)
  (ih (fun i => f (lift ord0 i)) (fun i => a (lift ord0 i))
    (fun i => integrals (lift ord0 i)))).
Qed.

(** Source for [aer_integral_cover_sum]: blueprint in:finish,
    eq:in:highermoment. Only the cardinality of the cover enters
    the sum of the distance moments. *)
Lemma aer_integral_cover_sum (n : nat) (f : 'I_n -> X -> R) (C : R) :
  (forall i, exists a : R, int (f i) a /\ a <= C) ->
  exists b : R, int (fun x => \sum_(i < n) f i x) b /\ b <= n%:R*C.
Proof.
move=> parts; have [a ha] := choice parts.
exists (\sum_(i < n) a i); split.
- exact (aer_integral_finite_sum (fun i => (ha i).1)).
have bound : (\sum_(i < n) a i) <= \sum_(i < n) C.
  by apply: ler_sum=> i _; exact (ha i).2.
by rewrite sumr_const card_ord -mulr_natl in bound.
Qed.

End ConfigurationSum.
