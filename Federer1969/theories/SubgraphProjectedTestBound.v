(** Federer (1969), 4.5.9, p. 488. A majorant for the projected
    variation bounds the action on every test dominated by a positive
    compact base gauge. The projection need only be continuous. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  ExteriorGrading FiniteExteriorPowers AlternatingPairing RealMetricBackground
  CurrentDomain CurrentSpaces CurrentCoefficientNorms CurrentDualNorm
  RealFunctionalNormUP PairingLinear MultivectorDualSealed
  CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP IsotropyGroupTopology
  MeasureUP MeasureBasic MeasurePushforward PushforwardMeasurableSets
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralComparison
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  CountablyMeasurableUP CountablyMeasurableBasic CountablyMeasurableSubsets
  BorelRegularMeasureUP RadonBorelRegularity RadonMeasureUP TopologicalBorel
  ContinuousBorelPreimages ContinuousRealIntegrandMeasurable
  ExtendedRealOrderTopology LebesgueProductIntegrands
  BorelDominatedNonnegativeIntegral RadonWeightedPushforwardIntegral
  RadonCompactScalarIntegral CompactSupportFunctionUP FunctionLatticeUP
  SummableRealFunctionUP NormalTopSlabForm CurrentWeakSequenceLimit
  SubgraphWeakProjectedVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphProjectedTestBound.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n d : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation EX := (real_norm_metric_space hNX).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C := (@current_space R h2 (n + 1) setT hU d).
Local Notation DT := (@current_test_space R h2 (n + 1) setT hU d).
Local Notation tv := (@current_test_value R h2 (n + 1) setT hU d).
Local Notation cv := (@current_value R h2 (n + 1) setT hU d).
Local Notation AN := (@current_form_comass R h2 (n + 1) d).
Local Notation amb T hT :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) d setT hU T hT).

Variable Y : topologicalType.
Variable p : EX -> Y.
Hypothesis hp : continuous p.
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R Y)).

Section ProjectedMeasure.
Variable nu : set Y -> \bar R.
Hypotheses (hNu : is_measure nu) (hNuR : is_radon_measure nu).
Local Notation F := (@radon_positive_compact_integral R Y nu hNu hNuR).

(** Source for [subgraph_projected_variation_test_bound]: in the
    smoothing limit in Federer 4.5.9, p. 488, any projected Radon
    variation bound can be tested on a compact base gauge. This uses
    the normalized current representation and 2.4.18, p. 90. *)
Lemma subgraph_projected_variation_test_bound (T : C)
    (hT : @is_integration_representable_current R h2 (n + 1) d setT hU T) :
  (forall B, (measure_pushforward p (amb T hT) B <= nu B)%E) ->
  forall h, Kplus h -> forall phi : DT,
    (forall x : X, AN (tv phi x) <= h (p x)) -> cv T phi <= F h.
Proof.
move=> hDom h hH phi hPhi.
pose rho := @NormalisedCurrent.measure R h2 (n + 1) d setT hU T hT.
pose xi := @NormalisedCurrent.auxiliary_density R h2 (n + 1) d setT hU T hT.
have hNR := @NormalisedCurrent.laws R h2 (n + 1) d setT hU T hT.
have hRep := normalised_distribution_representation_laws hNR.
have hm := distribution_representation_measure hRep.
have hr := distribution_representation_radon hRep.
pose q := fun y : UT => p (set_val y).
have hq : continuous q.
  move=> y; exact: (continuous_comp (@set_type_val_continuous EX setT y)
    (@hp (set_val y))).
pose lambda := measure_pushforward q rho.
have hLambda := measure_pushforward_is_measure q hm.
have hB := @radon_borel_regular R UT rho hm hr.
have hLambdaB B : borel_set B -> measure_measurable lambda B.
  move=> hB'; apply: pushforward_measurable_from_preimage.
  exact: (@borel_regular_borel_measurable R UT rho hm hB _
    (continuous_borel_preimage hq hB')).
have hDom' B : (lambda B <= nu B)%E.
  have hD := hDom B.
  by rewrite current_open_ambient_variation_actual in hD.
have hI := @radon_positive_compact_integral_laws R Y nu hNu hNuR h hH.
pose E := fun y : Y => (h y)%:E.
have hE : is_measure_integral nu (partial_function_total E) (F h)%:E.
  apply: (measure_integral_graph_equivalent _ hI) => y z.
  by rewrite real_total_integrand_graph.
pose U0 := ~` [set z : extended_real_line R | z = 0].
have hU0 : open U0 by rewrite /U0 openC; exact: @extended_real_zero_closed R.
have hZ := @measurable_function_open_preimage R Y (extended_real_line R)
  nu (partial_function_total E) hE.1 U0 hU0.
rewrite partial_function_total_preimage in hZ.
have hCount : measure_countably_measurable nu [set y | E y <> 0%E].
  apply: (@measurable_subset_countably_measurable R Y nu hNu _
    (real_function_support h) hZ).
    move=> y hy; case: (pselect (real_function_support h y)) => // hy'.
    exfalso; apply: hy.
    by rewrite /E (@real_function_zero_off_support R Y h y hy').
  apply: finite_measurable_set_countably_measurable.
    exact: (@radon_compact_measurable R Y nu hNu hNuR _ hH.1.2).
  exact: (@radon_compact_finite R Y nu hNuR _ hH.1.2).
have hPos y : (0 <= E y)%E by rewrite /E lee_fin; exact: hH.2.
have [b [hb [_ hLe]]] := @borel_dominated_nonnegative_integral R Y nu lambda
  hNu hLambda (@radon_borel_regular R Y nu hNu hNuR) E (F h)%:E
  hLambdaB hDom' hPos hCount hE.
have hb' : is_measure_integral lambda (real_total_integrand h) b.
  apply: (measure_integral_graph_equivalent _ hb) => y z.
  by rewrite real_total_integrand_graph.
have hh : continuous (fun y : UT => (h (q y) : real_line_metric R)).
  move=> y; exact: (continuous_comp (hq y) (hH.1.1 (q y))).
have hHMeas := @continuous_real_integrand_measurable R UT rho
  (fun y => h (q y)) hm hB hh.
have hPull := (@real_total_pushforward_integral_iff R UT Y rho hm q h
  hHMeas b).2 hb'.
rewrite -lee_fin; apply: (le_trans _ hLe).
apply: (@measure_integral_monotone R UT rho hm _ _ _ _
  (distribution_representation_action hRep phi) hPull).
apply: (measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm)) => y _.
exists (@MultivectorDual.evaluation R X d (xi y) (tv phi (set_val y)))%:E,
  (h (q y))%:E.
split; first exact/real_total_integrand_graph.
split; first exact/real_total_integrand_graph.
rewrite lee_fin MultivectorDual.laws.
apply: le_trans (ler_norm _) _.
have hPair := real_functional_norm_bound
  (@current_mass_pairing_norm R h2 (n + 1) d (xi y)) (tv phi (set_val y)).
rewrite pairing_rightE in hPair.
apply: le_trans hPair _.
have hAN := real_seminorm_nonnegative
  (@current_form_comass_real_norm R h2 (n + 1) d).1 (tv phi (set_val y)).
have hUnit := normalised_distribution_density_unit_bound hNR y.
apply: le_trans (ler_wpM2r hAN hUnit) _.
by rewrite mul1r; exact: hPhi.
Qed.

End ProjectedMeasure.

Variable nu : set Y -> \bar R.
Hypotheses (hNu : is_measure nu) (hNuR : is_radon_measure nu).
Local Notation F := (@radon_positive_compact_integral R Y nu hNu hNuR).

(** Source for [subgraph_projected_weak_limit_bound]: the projected
    estimates of Federer 4.5.9, p. 488, are preserved when the currents
    converge weakly and the base comparison measures converge on
    compact positive tests. The ambient limit is represented by
    integration and the bound holds on every set. *)
Lemma subgraph_projected_weak_limit_bound (u : nat -> C) (Q : C)
    (hUi : forall i, @is_integration_representable_current
      R h2 (n + 1) d setT hU (u i))
    (mui : nat -> set Y -> \bar R) (hMi : forall i, is_measure (mui i))
    (hRi : forall i, is_radon_measure (mui i)) :
  @is_current_weak_sequence_limit R h2 (n + 1) d setT hU u Q ->
  (forall i B, (measure_pushforward p (amb (u i) (hUi i)) B <= mui i B)%E) ->
  (forall h, Kplus h -> forall eps : R, 0 < eps -> exists N : nat,
    forall i, (N <= i)%N -> `|@radon_positive_compact_integral R Y
      (mui i) (hMi i) (hRi i) h - F h| < eps) ->
  exists hQ : @is_integration_representable_current R h2 (n + 1) d setT hU Q,
    forall B, (measure_pushforward p (amb Q hQ) B <= nu B)%E.
Proof.
move=> hWeak hD hI.
have hBounds h (hH : Kplus h) : exists b : nat -> R,
    (forall eps : R, 0 < eps -> exists N : nat, forall i, (N <= i)%N ->
      `|b i - F h| < eps) /\
    (forall i (phi : DT), (forall y : UT, AN (tv phi (set_val y)) <=
      h (p (set_val y))) -> cv (u i) phi <= b i).
  exists (fun i => @radon_positive_compact_integral R Y
    (mui i) (hMi i) (hRi i) h); split; first exact: hI h hH.
  move=> i phi hPhi.
  apply: (@subgraph_projected_variation_test_bound (mui i) (hMi i) (hRi i)
    (u i) (hUi i) (hD i) h hH phi).
  move=> x; exact: hPhi (exist _ x (mem_set Logic.I)).
have hQ := @subgraph_weak_projected_representable R h2 (n + 1) d setT hU
  Y p hp nu hNu hNuR u Q hWeak hBounds.
exists hQ.
exact: (@subgraph_weak_projected_variation R h2 (n + 1) d setT hU
  Y p hp nu hNu hNuR u Q hWeak hBounds hQ).
Qed.

End SubgraphProjectedTestBound.
