(** Kolasiński, Lemma 9.23. Restrict the large comparison
    solution with its weak gradient to the smaller ball.
    The compact tests are extended by zero before applying
    integration by parts on the large ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric RealNormUP NormDifferentialUP HilbertFormCompactness Hom FiniteCoordinates
  Distributions TestZeroExtensionUP TestZeroExtensionSealed CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence
  MeasurableFunctionUP
  RestrictedIntegralIdentity RestrictedFunctionMeasurability SubsetIntegralZeroRemainder
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension ExtendedRealOrderTopology
  SummableRealFunctionUP.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace DecayMeanComparisonAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonSobolevRestriction.
Variables (R : realType) (m k : nat) (s r : R).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation T := (inner_metric_space (IP m)).
Local Notation NX := (inner_norm (IP m)).
Local Notation NY := (inner_norm (IP k)).
Local Notation GX := (inner_norm_real_norm (IP m)).
Local Notation GY := (inner_norm_real_norm (IP k)).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation U a := [set x : T | NX (x-0) < a].
Local Notation hU a := (@gt_ball_norm_domain_interior R m 0 a).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu a := (measure_restrict Leb (U a)).
Local Notation laws a := (@distribution_smooth_laws R X Y NX NY GX GY (U a) (hU a)).
Local Notation value a := (@distribution_test_value R X Y NX NY GX GY (U a) (hU a)).
Local Notation D a f := (@current_map_differential R m k (U a) (value a f)).
Hypothesis radius : s <= r.
Local Lemma inside : U s `<=` U r.
Proof. by move=> x near; exact: (lt_le_trans near radius). Qed.
Local Notation ext := (@TestZeroExtension.operator R X Y NX NY GX GY (U s) (U r) (hU r)
  inside _ _ _ _ (laws s) (laws r)).
Local Notation integral a f v := (is_measure_integral (mu a) (real_total_integrand f) v%:E).

Local Lemma restrict_integral (f g : T -> R) v :
  (forall x, U s x -> f x = g x) -> (forall x, U r x -> ~ U s x -> f x = 0) ->
  integral r f v -> integral s g v.
Proof.
move=> agree zero integrated.
have measure_Leb := @euclidean_lebesgue_is_measure R m.
have measured a := @gt_ball_lebesgue_measurable R m 0 a.
have vanishes : measure_almost_everywhere_on Leb (U r `\` U s) [set x | (f x)%:E = 0%E].
  apply: (@measure_almost_everywhere_on_implication R T Leb _ _).2.
  apply: (@measure_almost_everywhere_mono R T Leb measure_Leb _ _ _ (measure_almost_everywhere_true measure_Leb)).
  by move=> x _ [large not_small]; change ((f x)%:E = 0%E); rewrite (zero x large not_small).
have cut := (@restricted_integral_zero_extension_iff R T Leb measure_Leb (U r) _ _ (measured r)).1 integrated.
have cut' : is_measure_subset_integral Leb (U r) (partial_function_total (fun x => (f x)%:E)) v%:E.
  apply: (measure_integral_graph_equivalent _ cut)=> x z.
  case: (pselect (U r x))=> xr.
  - by rewrite !partial_function_zero_extension_on // real_total_integrand_graph.
  by rewrite !partial_function_zero_extension_off.
have smaller := @subset_integral_zero_remainder R T Leb measure_Leb (U s) (U r) _ _ inside vanishes cut'.
apply: (@restricted_integral_zero_extension_iff R T Leb measure_Leb (U s) _ _ (measured s)).2.
apply: (measure_integral_graph_equivalent _ smaller)=> x z.
case: (pselect (U s x))=> xs.
- rewrite !partial_function_zero_extension_on // real_total_integrand_graph.
  by change ((f x)%:E = z <-> (g x)%:E = z); rewrite (agree x xs).
by rewrite !partial_function_zero_extension_off.
Qed.

Theorem mk2_9_23_comparison_sobolev_restriction p (u : X -> Y) (F : X -> Hom X Y) :
  1 <= p -> @mk2_6_2_vector_w1p R m k (U r) (hU r) p u F ->
  @mk2_6_2_vector_w1p R m k (U s) (hU s) p u F.
Proof.
move=> p1 [meas_u [meas_F [lp_u [lp_F weak]]]].
have m_r := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U r).
have nested : measure_restrict (mu r) (U s) = mu s.
  apply: funext=> E; rewrite /measure_restrict.
  congr (Leb _); apply/seteqP; split.
  - by move=> x [_ H].
  move=> x [xs xE]; by split; [exact: inside x xs|split].
have measured_restriction (A : topologicalType) (f : partial_function T A) :
  is_measure_measurable_function (mu r) f -> is_measure_measurable_function (mu s) f.
  rewrite -nested; exact: (@measurable_function_for_restricted_measure R T A (mu r) m_r (U s) f).
split; first exact: (measured_restriction _ _ meas_u).
split; first exact: (measured_restriction _ _ meas_F).
split; first exact: (@gt_ball_lp_restriction R m 0 p s r _ p1 radius lp_u).1.
split; first exact: (@gt_ball_lp_restriction R m 0 p s r _ p1 radius lp_F).1.
move=> i theta.
have [a [first second]] := weak i (ext theta).
have gradients x := @mk2_9_23_extended_test_gradient R m k (U s) (U r) (hU s) (hU r) inside theta x.
have extension := @TestZeroExtension.laws R X Y NX NY GX GY (U s) (U r) (hU r) inside
  _ _ _ _ (laws s) (laws r).
have [original zero] := extension.
have dot0 y : dot y 0 = 0.
  by rewrite /euclidean_inner_product; apply: big1=> j _; rewrite ffunE mulr0.
exists a; split.
- apply: (@restrict_integral _ _ _ _ _ first).
  + by move=> x xs; rewrite ((gradients x).1 xs).
  by move=> x xr outside; rewrite ((gradients x).2 xr outside) hom_zeroE dot0.
apply: (@restrict_integral _ _ _ _ _ second).
- move=> x xs.
  by have h : value r (ext theta) x = value s theta x := original theta x xs; rewrite h.
move=> x xr outside.
by have h : value r (ext theta) x = 0 := zero theta x xr outside; rewrite h dot0.
Qed.

End DecayComparisonSobolevRestriction.
