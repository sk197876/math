(** Federer (1969), 4.5.15, p. 511. The scalar specialization
    of the polar integral in 3.2.13, p. 250, for the log-log
    radial example. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric RealNormUP EuclideanLebesgueDimensions LebesgueScalarMeasure
  HausdorffMeasure HausdorffUnitSphereMass SphereConstantIntegral EuclideanBallVolume
  PolarUnitSphereFormula PolarUnitSphereIntegral
  PartialFunctionUP PartialZeroExtension PartialDensityProduct
  MeasureUP MeasureAlmostUP MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralComparison
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureNonnegativeIntegral MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic RealTotalCharacteristicBounds LatticeL1ApproximationLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_critical_nonnegative_integral_comparison]:
    comparison with the integrable radial majorant in Federer
    4.5.15, p. 511, using 2.4.4(5), p. 82. *)
Lemma subgraph_critical_nonnegative_integral_comparison (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (f g : X -> R) (b : R) :
  is_measure_measurable_function mu (real_total_integrand f) ->
  (forall x, 0 <= f x) -> (forall x, f x <= g x) ->
  is_measure_integral mu (real_total_integrand g) b%:E ->
  exists a : R, 0 <= a <= b /\ is_measure_integral mu (real_total_integrand f) a%:E.
Proof.
move=> hf h0 hLe hg.
have hOrder := @real_total_pointwise_order_almost R X mu hm f g hLe.
have [a [c [ha [hc hAc]]]] := @measurable_integral_comparison R X mu hm
  (real_total_integrand f) (real_total_integrand g) hf hg.1 hOrder
  (or_introl (ex_intro _ b%:E (conj hg (ltry b)))).
have eC := measure_integral_unique hc hg.
rewrite eC in hAc.
have hPos := @measure_integral_monotone R X mu hm
  (real_total_integrand (fun _ : X => 0)) (real_total_integrand f) 0%:E a
  (real_total_zero_integral hm) ha
  (@real_total_pointwise_order_almost R X mu hm (fun _ => 0) f h0).
case: a ha hAc hPos=> [a| |] ha hAc hPos.
- exists a; split=> //; by rewrite -!lee_fin hPos hAc.
- by move: hAc; rewrite leNgt ltry.
- by move: hPos; rewrite leNgt ltNyr.
Qed.

Section SubgraphCriticalRadialIntegral.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (n-1)).
Local Notation S := [set x : X | N x = 1].
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation alpha := (euclidean_unit_ball_volume R n).

Variable v : R -> R.
Hypothesis hNonnegative : forall r, 0 <= v r.
Local Notation g := (fun x : X => v (N x)).

Local Lemma critical_sphere_weight (r : R) : 0 < r ->
  partial_function_graph (weighted_unit_sphere_integral (real_total_integrand g)) r
    (((v r*r^+(n-1))%:E * H S)%E).
Proof.
move=> hr.
have he x : N x = 1 -> g (r *: x) = v r.
  by move=> hx; rewrite inner_normZ (gtr0_norm hr) hx mulr1.
have hI := @sphere_constant_subset_integral R n (n-1) 1 (v r)
  (fun x => g (r*:x)) (hNonnegative r) he.
have hInner : partial_function_graph (unit_sphere_dilation_integral (real_total_integrand g)) r
    ((v r)%:E * H S)%E.
  apply/unit_sphere_dilation_integral_graph.
  apply: (measure_integral_graph_equivalent _ hI)=> x z.
  by rewrite !partial_function_zero_extension_graph.
apply/partial_density_product_graph.
exists ((v r)%:E * H S)%E, (r^+(n-1))%:E.
split; first exact hInner.
split; first reflexivity.
by rewrite muleAC -EFinM.
Qed.

(** Source for [subgraph_critical_radial_integral]: the first equality
    in the display of Federer 4.5.15, p. 511, by 3.2.13, p. 250.
    For a nonnegative measurable radial integrand the source polar
    formula allows an infinite integral before the one-dimensional
    calculation identifies its finite value. *)
Theorem subgraph_critical_radial_integral (a : R) :
  (0 < n)%N ->
  is_measure_measurable_function mu (real_total_integrand g) ->
  (forall r, r <= 0 -> v r = 0) ->
  is_measure_integral L (real_total_integrand (fun r => v r * r^+(n-1))) a%:E ->
  is_measure_integral mu (real_total_integrand g) (n%:R*alpha*a)%:E.
Proof.
move=> hn hMeas hZero hRadial.
have hPos := @real_total_nonnegative_almost R X mu hm g
  (fun x => hNonnegative (N x)).
have [b [hb hOuter]] := @polar_unit_sphere_integral_formula R n g hn
  (nonnegative_measurable_function_integrable hm hMeas hPos).
pose c := n%:R*alpha.
have hValue := @real_total_integral_scale R R L (lebesgue_scalar_is_measure R)
  (fun r => v r*r^+(n-1)) a c hRadial.
have hExact : is_measure_subset_integral L [set r : R | 0 < r]
    (weighted_unit_sphere_integral (real_total_integrand g)) (c*a)%:E.
  apply: (measure_integral_graph_equivalent _ hValue)=> r z.
  rewrite partial_function_zero_extension_graph real_total_integrand_graph.
  case: (ltP 0 r)=> hr.
  - have hSphere := critical_sphere_weight hr.
    rewrite (@hausdorff_unit_sphere_mass R n hn) -EFinM mulrC -/c in hSphere.
    split.
    + move=> he; left; split=> //; by rewrite -he.
    + move=> [[_ he]|[hNo _]]; last by exfalso; exact: hNo hr.
      exact: (partial_function_single_valued hSphere he).
  - rewrite (hZero r hr) mul0r mulr0.
    split.
    + move=> he; right; split; last exact: esym he.
      change (~ is_true (0 < r)); by rewrite ltNge hr.
    + move=> [[hR _]|[_ he]]; last exact: esym he.
      by move: hR; rewrite /= ltNge hr.
have hEq := measure_integral_unique hOuter hExact.
by rewrite -hEq.
Qed.
End SubgraphCriticalRadialIntegral.
