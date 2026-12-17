(** Federer (1969), 4.5.9(23), p. 484, and (30), p. 486.
    In dimension one a compactly supported absolutely
    continuous representative is essentially bounded
    by the integral of the absolute derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealMetricBackground LocallyAbsolutelyContinuousCurve
  MetricCurveAbsoluteContinuityBasic RealDerivativeRepresentative ACDerivativePrimitiveDensity
  LebesgueScalarMeasure IntervalBumpFunctions TopologicalBorel BorelRegularMeasureUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  MeasureIntegralUP MeasureIntegralComparison MeasureIntegralAlmostEquality
  MeasureNonnegativeLowerIntegral MeasureSubsetIntegral MeasureIntegralUniqueness MeasureIntegralBounds
  SubsetAbsoluteIntegral RealTotalCharacteristicBounds SummableRealFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension ExtendedRealPartial ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyScalarACL.
Variable R : realType.
Local Notation L := (real_line_metric R).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (@lebesgue_scalar_is_measure R).
Variables u g : R -> R.
Hypothesis hAC : is_locally_absolutely_continuous_curve (u : R -> L).
Hypothesis hDer : measure_almost_everywhere mu
  [set x : L | real_derivative_representative u x = g x].
Variable M : R.
Hypothesis hM : is_measure_integral mu (real_total_integrand (fun x : L => `|g x|)) M%:E.

(** Source for [subgraph_morrey_scalar_acl_increment]:
    the one-dimensional oscillation estimate in Federer
    4.5.9(23), p. 484. In the absolutely continuous case,
    2.9.20(1), p. 165, identifies each increment as the
    differential integral. Use the integral comparison
    in 2.4.4(5), (7), p. 82. *)
Lemma subgraph_morrey_scalar_acl_increment a b : a < b -> `|u b-u a| <= M.
Proof.
move=> hab.
have hBV := locally_absolutely_continuous_curve_finite_variation hAC.
have hACL := (@metric_absolute_continuity_real_agreement R u a b).1 (@hAC a b hab).
have hI := @absolutely_continuous_derivative_primitive_density R u a b
  hBV hab hACL a b (lexx _) (ltW hab) (lexx _).
pose I := [set x : L | x \in `[a,b]].
pose h := real_total_integrand (real_derivative_representative u).
pose k := real_total_integrand (g : L -> R).
have hAe : measure_almost_equal mu
    (partial_function_zero_extension (0 : extended_real_line R) I h)
    (partial_function_zero_extension (0 : extended_real_line R) I k).
  apply: (@measure_almost_everywhere_mono R L mu hm _ _ _ hDer)=> x hx.
  case: (pselect (I x))=> hIx.
  - exists (g x)%:E; split; apply/partial_function_zero_extension_graph; left; split=> //;
      apply/real_total_integrand_graph; by rewrite ?(hx : real_derivative_representative u x = g x).
  - exists 0%E; split; apply/partial_function_zero_extension_graph; right; by split.
have hGI := @measure_integral_almost_equal R L mu hm _ _ (u b-u a)%:E hI hAe.
have [J [hJ hN]] := @subset_integral_absolute_bound R L mu hm I k (u b-u a) hGI.
have hLe : (J <= M%:E)%E.
  apply: (@measure_integral_monotone R L mu hm _ _ _ _ hJ hM).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> x _.
  case: (pselect (I x))=> hx.
  - exists (`|g x|)%:E, (`|g x|)%:E; split.
      apply/partial_function_zero_extension_graph; left; split=> //.
      exists (g x)%:E; split; first exact/real_total_integrand_graph.
      by rewrite abse_EFin.
    split; first exact/real_total_integrand_graph.
    exact: lexx.
  - exists 0%E, (`|g x|)%:E; split.
      apply/partial_function_zero_extension_graph; right; by split.
    split; first exact/real_total_integrand_graph.
    by rewrite lee_fin normr_ge0.
by rewrite -lee_fin; exact: (le_trans hN hLe).
Qed.

(** Source for [subgraph_morrey_scalar_acl_essential_bound]:
    compact support fixes the zero height used with the
    oscillation bound of Federer 4.5.9(23), p. 484.
    A whole interval disjoint from the support has positive
    Lebesgue measure by 2.7.16, pp. 134–135. *)
Theorem subgraph_morrey_scalar_acl_essential_bound (f : R -> R) (c : R) :
  measure_almost_everywhere mu [set x : L | f x = u x] ->
  (forall x, c < x -> f x = 0) ->
  measure_almost_everywhere mu [set x : L | `|f x| <= M].
Proof.
move=> hF hOff.
have hPos := @real_total_nonnegative_almost R L mu hm (fun x => `|g x|) (fun x => normr_ge0 _).
have hM0 := @measure_lower_integral_nonnegative R L mu hm _ hPos.
have e := measure_lower_integral_unique (measure_lower_integral_specification mu _) hM.2.2.
rewrite e lee_fin in hM0.
have hAnchor : exists a : R, u a = 0.
  pose I := [set x : L | x \in `[c+1,c+2]].
  have hOrder : c+1<=c+2 by lra.
  have hI : (0 < mu I)%E by rewrite /I lebesgue_scalar_segment // lte_fin; lra.
  apply: contrapT=> hNo.
  have hNull : mu I = 0%E.
    apply: (measure_null_subset hm _ hF)=> x hx hEq.
    have hCx : c < x.
      have hx' : c+1<=x<=c+2 by move: hx; rewrite /I /= in_itv.
      apply: (lt_le_trans _ (andP hx').1).
      by rewrite ltrDl.
    apply: hNo; exists x.
    by rewrite -(hEq : f x = u x) hOff.
  by rewrite hNull ltxx in hI.
have [a ha] := hAnchor.
apply: (measure_almost_everywhere_mono hm _ hF)=> x hx.
change (`|f x| <= M); rewrite (hx : f x = u x).
have [hax|hxa] := ltP a x.
- by move: (subgraph_morrey_scalar_acl_increment hax); rewrite ha subr0.
- case: (eqVneq x a)=> [->|hNe]; first by rewrite ha normr0.
  have hxa' : x < a by rewrite lt_neqAle hNe hxa.
  by move: (subgraph_morrey_scalar_acl_increment hxa'); rewrite ha sub0r normrN.
Qed.
End SubgraphMorreyScalarACL.
