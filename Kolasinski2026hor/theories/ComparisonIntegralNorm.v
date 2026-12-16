(** Kolasiński, Lemma 10.16(a), integral alternative. A finite
    coefficient space has an equivalent norm given by integrals
    of the pointwise norms of its evaluations. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import Hom Bilinear LinearBasis RealNormUP FiniteNormEquivalence MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralComparison MeasureIntegralBounds
  PartialFunctionUP PartialExtendedOrderLoci MeasureNonnegativeZero MeasureNonnegativeLowerIntegral
  RealTotalCharacteristicBounds SummableRealFunctionUP SummableRealArithmetic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonIntegralNorm.
Variables (R : realType) (X : choiceType) (V W : lmodType R).
Variables (mu : set X -> \bar R) (ev : X -> Hom V W) (N : W -> R).
Local Notation integrand v := (real_total_integrand (fun x => N (ev x v))).

Theorem mk2_10_16_integral_norm_comparison (G : V -> R) b (e : 'I_b -> V) :
  is_measure mu -> is_real_norm N -> is_real_norm G -> is_basis e ->
  (forall v, exists c : R, is_measure_integral mu (integrand v) c%:E) ->
  (forall v, measure_almost_everywhere mu [set x | ev x v = 0] -> v = 0) ->
  exists C : R, 0 < C /\ forall v c, is_measure_integral mu (integrand v) c%:E -> G v <= C*c.
Proof.
move=> measure_mu norm_N norm_G basis_e integrable separates.
pose J v := projT1 (cid (integrable v)).
have value v := projT2 (cid (integrable v)).
have unique v c : is_measure_integral mu (integrand v) c%:E -> J v = c.
  move=> vc; exact: EFin_inj (measure_integral_unique (value v) vc).
have monotone (u v : X -> R) c d :
    is_measure_integral mu (real_total_integrand u) c%:E ->
    is_measure_integral mu (real_total_integrand v) d%:E ->
    (forall x, u x <= v x) -> c <= d.
  move=> int_u int_v compare; rewrite -lee_fin.
  apply: (@measure_integral_monotone R X mu measure_mu _ _ _ _ int_u int_v).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu))=> x _.
  exists (u x)%:E, (v x)%:E.
  by rewrite !real_total_integrand_graph lee_fin; split; [|split; last exact: compare].
have norm_J : is_real_norm J.
  split.
  - constructor.
    + move=> v; rewrite -lee_fin.
      rewrite (_ : (J v)%:E = measure_lower_integral mu (integrand v)); last first.
        exact: (measure_lower_integral_unique (value v).2.2 (measure_lower_integral_specification mu (integrand v))).
      apply: (@measure_lower_integral_nonnegative R X mu measure_mu).
      exact: (@real_total_nonnegative_almost R X mu measure_mu (fun x => N (ev x v))
        (fun x => real_seminorm_nonnegative norm_N.1 (ev x v))).
    + move=> a v; apply: unique.
      have scaled := @real_total_integral_scale R X mu measure_mu (fun x => N (ev x v)) (J v) `|a| (value v).
      have pointwise : (fun x => N (ev x (a *: v))) = (fun x => `|a|*N (ev x v)).
        by apply: funext=> x; rewrite (linZ (hom_linear (ev x))) (real_seminorm_scale norm_N.1).
      by rewrite pointwise.
    + move=> v w.
      have sum := @real_total_integral_add R X mu measure_mu (fun x => N (ev x v)) (fun x => N (ev x w))
        (J v) (J w) (value v) (value w).
      apply: (@monotone (fun x => N (ev x (v+w))) (fun x => N (ev x v)+N (ev x w))
        (J (v+w)) (J v+J w) (value (v+w)) sum)=> x.
      rewrite (linD (hom_linear (ev x))).
      exact: (real_seminorm_triangle norm_N.1 (ev x v) (ev x w)).
  move=> v zero; apply: separates.
  have vc : is_measure_integral mu (integrand v) 0%E.
    change (is_measure_integral mu (integrand v) (0:R)%:E).
    rewrite -zero; exact: value v.
  have nonneg := @real_total_nonnegative_almost R X mu measure_mu (fun x => N (ev x v))
    (fun x => real_seminorm_nonnegative norm_N.1 (ev x v)).
  have equal := @nonnegative_integral_zero_almost_equal R X mu measure_mu _ vc nonneg.
  apply: (measure_almost_everywhere_mono measure_mu _ equal)=> x [a [graph a0]].
  apply: norm_N.2.
  apply: EFin_inj; rewrite -[(0:R)%:E]/(0 : \bar R) a0.
  exact: (real_total_integrand_graph _ _ _).1 graph.
have [C C0 comparison] := @finite_norm_comparison R V J G norm_J norm_G b e basis_e.
exists C; split; first exact C0.
by move=> v c vc; rewrite -(unique v c vc); exact: comparison.
Qed.

End ComparisonIntegralNorm.
