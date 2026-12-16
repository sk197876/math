(** Menne (2012), proof of 5.7(7), pp. 30–31.
    Apply the weighted coarea formula on a finite
    rectifiable portion of the integral varifold's carrier.
    Its natural fibre sum integrates to the mass of nu
    on that portion. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  EuclideanProjectionMetric EuclideanProjectionSpace OrthogonalInjectionSpaces
  HausdorffMeasure HausdorffClosedCoverAgreement RectifiableSetUP
  BorelFunctionUP BorelFunctionBasic TopologicalBorel BorelRegularMeasureUP RadonBorelRegularity
  RealMetricBackground MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureDensity MeasureDensityUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureSubsetIntegral MeasureApproximateJacobian
  SummableRealFunctionUP PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  PartialFunctionSourceRestriction PartialMetricLipschitz MeasurableFunctionUP
  MeasurableTotalPiecewise MeasurableGraphEquivalence MeasureStepIntegralIdentification BVCurveMeasurable
  RealFiniteDensityIntegral DensityCharacteristicIntegral RestrictedIntegralIdentity
  RealSubsetIntegralGraph PushforwardIntegral ContinuousRadonDensity HilbertFormCompactness
  NormMetric MetricDensities.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardRectifiableVarifolds AllardRectifiableStructure AllardRectifiableSeries AllardIntegralCarrier
  AllardIntegralCarrierTangent AllardDisintegration.
From Menne2012 Require Import NaturalFibreMultiplicity DefectProjectionJacobian
  DefectApproximateJacobian DefectWeightedCoarea.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectIntegralCoarea.
Variables (R : realType) (m n : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm P)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation HX := (@hausdorff_measure R X m).
Local Notation HY := (@hausdorff_measure R Y m).
Variable p : orthogonal_projection_metric_space R n m.
Local Notation pmap := (euclidean_projection_linear p).
Local Notation L := (hom_of_linear pmap).
Local Notation J := (menne_defect_bundle_jacobian L).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Local Notation nu := (menne_defect_jacobian_measure L V).

Theorem menne_defect_integral_weighted_coarea_carrier :
  (m <= n)%N -> is_integral_varifold V ->
  exists C : set X, exists multiplicity : X -> nat,
    [ /\ @is_locally_rectifiable_set R n m C,
      (forall B : set X, (HX (C `&` B) <= mu B)%E),
      (forall x, ~ C x -> multiplicity x = 0%N),
      mu = measure_with_density HX (real_total_integrand (fun x => ((multiplicity x)%:R : R))) /\
      measure_almost_everywhere HX
        [set x | partial_function_graph (@metric_density R XN m mu) x ((multiplicity x)%:R : R)%:E] &
      forall (A : set X) (W : set Y),
        borel_set A -> A `<=` C -> is_measure_m_rectifiable HX m A ->
        is_measure_m_rectifiable HY m W -> measure_measurable HY W ->
        (forall x, A x -> W (pmap x)) ->
        is_measure_subset_integral HY W
          (partial_function_total (@menne_natural_fibre_sum R X Y pmap A multiplicity)) (nu A) ].
Proof.
move=> dimension integral_V.
have rectifiable_V := integral_varifold_rectifiable integral_V.
have [C [g [rectifiable_C domination support_g meas_g [weight_mu density_g]]]] :=
  allard_integral_carrier_data integral_V.
have [t [borel_t tangent_t image_V]] := allard_3_5_1_b_pushforward dimension rectifiable_V.
have density_data := conj weight_mu density_g.
exists C, g; split=> // A W borel_A subset_C rectifiable_A rectifiable_W meas_W sub_W.
have measure_H := @hausdorff_measure_is_measure R X m.
have regular_H := @hausdorff_measure_borel_regular R X m.
have [measure_mu radon_mu] := allard_3_1 rectifiable_V.1.
have meas_A := @borel_regular_borel_measurable R X HX measure_H regular_H A borel_A.
have restrict_domination B : (HX (A `&` B) <= mu B)%E.
  apply: le_trans _ (domination B).
  by apply: (measure_mono measure_H)=> x [hx hB]; split=> //; exact: subset_C hx.
pose j x := J ((x, t x) : GB).
have jacobian_graph : measure_almost_everywhere_on HX A
    [set x | partial_function_graph (measure_approximate_jacobian (measure_restrict HX A) m m
      (partial_function_source_restrict A (partial_function_total pmap))) x (j x)].
  have compare := allard_integral_carrier_tangent integral_V meas_A rectifiable_A.2 restrict_domination.
  have compare_t : measure_almost_everywhere_on HX A
      (partial_function_agreement (@approximate_tangent_plane R n m mu) (partial_function_total t)).
    have h := restrict_domination (~` partial_function_agreement
      (@approximate_tangent_plane R n m mu) (partial_function_total t)).
    change (is_true ((HX (A `\` partial_function_agreement
      (@approximate_tangent_plane R n m mu) (partial_function_total t)) <=
      mu (~` partial_function_agreement (@approximate_tangent_plane R n m mu)
        (partial_function_total t)))%E)) in h.
    rewrite (tangent_t : mu (~` partial_function_agreement
      (@approximate_tangent_plane R n m mu) (partial_function_total t)) = 0%E) in h.
    by apply/eqP; rewrite eq_le h (measure_nonnegative measure_H).
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (measure_almost_everywhere_mono measure_H _
    (measure_almost_everywhere_and measure_H
      ((measure_almost_everywhere_on_implication _ _ _).1 compare)
      ((measure_almost_everywhere_on_implication _ _ _).1 compare_t))).
  move=> x [at_x at_t] hx.
  have [S [graph_mu graph_A]] := at_x hx.
  have [T [graph_mu' graph_t]] := at_t hx.
  change (t x = T) in graph_t.
  change (partial_function_graph (measure_approximate_jacobian (measure_restrict HX A) m m
      (partial_function_source_restrict A (partial_function_total pmap))) x (j x)).
  rewrite /j graph_t -(partial_function_single_valued graph_mu graph_mu').
  exact: (@menne_defect_approximate_projection_jacobian R m n p HX A x S measure_H graph_A).
pose weight x : R := (g x)%:R.
have weight_density : is_measure_density HX (real_total_integrand weight) mu.
  by rewrite weight_mu; exact: measure_with_density_laws.
have positive_weight x : 0 <= weight x by rewrite /weight ler0n.
have nonnegative_weight := @continuous_radon_density_nonnegative R X HX measure_H weight positive_weight.
pose graph (x : X) := ((x, t x) : GB).
pose cut x := if `[< A x >] then j x else 0.
have continuous_J := @menne_defect_bundle_jacobian_continuous R m n L.
have J_bounds z : 0 <= J z <= 1.
  exact: (@menne_defect_bundle_jacobian_bounds R m n L (orthogonal_projection_map_projection p) z).
have borel_j : is_borel_function (j : X -> real_line_metric R).
  exact: (borel_function_composition (graph_map_borel borel_t) (continuous_borel_function continuous_J)).
have meas_cut (eta : set X -> \bar R) :
    is_measure eta -> is_borel_regular_measure eta ->
    is_measure_measurable_function eta (real_total_integrand cut).
  move=> measure_eta regular_eta.
  apply: (@measurable_partial_real_embedding R X eta measure_eta).
  have zero_continuous : continuous (fun _ : X => (0 : real_line_metric R)) by exact: cst_continuous.
  have h := @measurable_total_piecewise R X (real_line_metric R) eta measure_eta A j (fun _=>0)
    (borel_regular_borel_measurable measure_eta regular_eta borel_A)
    (borel_map_measure_measurable measure_eta regular_eta borel_j)
    (borel_map_measure_measurable measure_eta regular_eta (continuous_borel_function zero_continuous)).
  apply: (measurable_function_graph_equivalent _ h)=> x b.
  change ((if pselect (A x) then j x else 0) = b <-> cut x = b).
  by rewrite /cut; case: asboolP=> hA; case: pselect=> hA' //; contradiction.
have integral_bundle := @allard_weight_cut_integral R n m V rectifiable_V.1 J A
  continuous_J J_bounds borel_A.
pose cut_bundle (z : GB) := if `[< A z.1 >] then J z else 0.
have integral_mu : is_measure_integral mu (real_total_integrand cut) (nu A).
  have graph_cut x a : partial_function_graph (real_total_integrand cut) x a <->
      partial_function_graph (partial_function_precompose graph (real_total_integrand cut_bundle)) x a.
    by [].
  have measurable_graph := measurable_function_graph_equivalent graph_cut
    (meas_cut mu measure_mu (radon_borel_regular measure_mu radon_mu)).
  apply: (measure_integral_graph_equivalent (fun x a => iff_sym (graph_cut x a))).
  apply: (@measure_pushforward_integral_iff R X GB mu measure_mu graph _ measurable_graph _).2.
  by rewrite -image_V; exact: integral_bundle.
have integral_H := (@real_finite_density_integral_iff R X HX mu measure_H weight cut
  weight_density meas_g nonnegative_weight (meas_cut HX measure_H regular_H) (nu A)).1 integral_mu.
have source_integral : is_measure_integral (measure_restrict HX A)
    (real_total_integrand (fun x => weight x * j x)) (nu A).
  have on_A x : A x -> cut x * weight x = weight x * j x.
    by move=> hx; rewrite /cut asboolT // mulrC.
  have off_A x : ~ A x -> cut x * weight x = 0.
    by move=> hx; rewrite /cut asboolF // mul0r.
  apply: (@restricted_integral_zero_extension_iff R X HX measure_H A _ _ meas_A).2.
  exact: (@real_subset_integral_total R X HX A _ _ (nu A) on_A off_A).2 integral_H.
have weight_integrable : is_measure_integrable (measure_restrict HX A) (real_total_integrand weight).
  exists (mu A).
  apply: (@restricted_integral_zero_extension_iff R X HX measure_H A _ _ meas_A).2.
  exact: (@measurable_density_subset_integral R X HX mu measure_H _ A
    weight_density nonnegative_weight meas_g meas_A).
have lipschitz : exists l, @is_partial_metric_lipschitz_bound R X Y
    (partial_function_source_restrict A (partial_function_total pmap)) l.
  exists 1; split; first exact: ler01.
  move=> x y a b [_ <-] [_ <-]; rewrite mul1r.
  exact: euclidean_projection_nonexpanding.
have [value [source_value fibre_value]] := @menne_defect_weighted_coarea
  R m n A W pmap g j rectifiable_A meas_A rectifiable_W meas_W lipschitz sub_W
  weight_integrable jacobian_graph.
by rewrite -(measure_integral_unique source_value source_integral).
Qed.

Theorem menne_defect_integral_weighted_coarea :
  (m <= n)%N -> is_integral_varifold V ->
  exists C : set X, exists multiplicity : X -> nat,
    [ /\ @is_locally_rectifiable_set R n m C,
      (forall B : set X, (HX (C `&` B) <= mu B)%E),
      measure_almost_everywhere HX
        [set x | partial_function_graph (@metric_density R XN m mu) x ((multiplicity x)%:R : R)%:E] &
      forall (A : set X) (W : set Y),
        borel_set A -> A `<=` C -> is_measure_m_rectifiable HX m A ->
        is_measure_m_rectifiable HY m W -> measure_measurable HY W ->
        (forall x, A x -> W (pmap x)) ->
        is_measure_subset_integral HY W
          (partial_function_total (@menne_natural_fibre_sum R X Y pmap A multiplicity)) (nu A) ].
Proof.
move=> dimension integral_V.
have [C [g [rectifiable_C domination _ [_ density_g] coarea]]] :=
  menne_defect_integral_weighted_coarea_carrier dimension integral_V.
by exists C, g.
Qed.

End DefectIntegralCoarea.
