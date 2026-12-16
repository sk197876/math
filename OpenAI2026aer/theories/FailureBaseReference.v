(** OpenAI (2026), Lemma 7.2. A nonnegative test on the horizontal image. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  RealMetricBackground MetricClosedBalls HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP BorelRegularMeasureUP TopologicalBorel MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic RealSubsetIntegralGraph RestrictedIntegralIdentity
  ExtendedRealOrderTopology MeasureSubsetIntegral BorelFunctionUP FiniteDominatedNonnegativeIntegral.
From OpenAI2026aer Require Import FailureBaseArea.
From Federer Require Import CompactFiniteMeasurePushforward HausdorffClosedCoverAgreement
  BorelRegularMeasureUP MeasureIntegralGraphEquivalence PartialFunctionUP MeasureIntegralUniqueness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureBaseReference.
Variable R : realType.
Variables (X Y : metricType R) (m : nat).
Local Notation HX := (@hausdorff_measure R X m).
Local Notation HY := (@hausdorff_measure R Y m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (K : set X) (F : X -> Y) (G : Y -> X).
Local Notation nu := (measure_pushforward F (measure_restrict HX K)).

(** Source for [aer_failure_base_reference]: blueprint ce:failed,
    eq:ce:physicalparameters. Apply the two area estimates
    to a nonnegative test vanishing off the smaller disk. *)
Theorem aer_failure_base_reference (a b : R) (D : set Y) (u : Y -> R) I J :
    0 < a -> 0 < b -> compact K -> (HX K < +oo)%E -> continuous F ->
    (forall x, K x -> G (F x) = x) -> D `<=` F @` K -> borel_set D ->
    is_metric_lipschitz_bound K F a ->
    is_metric_lipschitz_bound (F @` K) G b ->
    (forall z, 0 <= u z) -> (forall z, ~ D z -> u z = 0) ->
    int nu u I -> int HY u J ->
    J <= a^+m* I /\ I <= b^+m* J.
Proof.
move=> ap bp ck fk cf back sub bd lf lg nn off ni hi.
have mx := @hausdorff_measure_is_measure R X m.
have my := @hausdorff_measure_is_measure R Y m.
have by0 := @hausdorff_measure_borel_regular R Y m.
have [mn [bn _]] := @compact_finite_continuous_pushforward R X Y HX mx
  (@hausdorff_measure_borel_regular R X m) K F (@metric_hausdorff R Y) ck fk cf.
have area := @aer_failure_base_area R X Y m K F G a b D back sub lf lg.
pose f z := ((u z)%:E : extended_real_line R).
have fn z : (0 <= f z)%E by rewrite /f lee_fin.
have convert (M : set Y -> \bar R) (a0 : R) (proof : int M u a0) :
    is_measure_integral M (partial_function_total f) a0%:E.
  apply: (@measure_integral_graph_equivalent R Y M _ _ _ _ proof)=> x z.
  by rewrite real_total_integrand_graph.
split.
- have mr := measure_restrict_is_measure my D.
  have br Z (bz : borel_set Z) : measure_measurable (measure_restrict HY D) Z.
    exact (measure_restrict_measurable D (borel_regular_borel_measurable my by0 bz)).
  have [d [di [_ le]]] := @FiniteDominatedNonnegativeIntegral.finite_dominated_nonnegative_integral
    R Y nu (measure_restrict HY D) mn mr bn f I (a^+m) (exprn_gt0 _ ap)
    br (fun Z => (area Z).1) fn (convert _ _ ni).
  have md := borel_regular_borel_measurable my by0 bd.
  have si := (@real_subset_integral_total R Y HY D u u J%:E (fun _ _ => erefl) off).2 hi.
  have ri := (@restricted_integral_zero_extension_iff R Y HY my D _ J%:E md).2 si.
  by rewrite (measure_integral_unique di (convert _ _ ri)) -EFinM lee_fin in le.
have [d [di [_ le]]] := @FiniteDominatedNonnegativeIntegral.finite_dominated_nonnegative_integral
  R Y HY nu my mn by0 f J (b^+m) (exprn_gt0 _ bp)
  (fun _ bz => borel_regular_borel_measurable mn bn bz) (fun Z => (area Z).2) fn (convert _ _ hi).
by rewrite (measure_integral_unique di (convert _ _ ni)) -EFinM lee_fin in le.
Qed.
End FailureBaseReference.
