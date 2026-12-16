(** Kolasiński, Lemma 9.18. Subtract the integral on the good
    fibres and bound the residual first variation by the mass of its
    thin-cylinder support. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  RestrictedAlmostEverywhere RestrictedIntegralIdentity RestrictedFunctionMeasurability
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureIntegralSplitting
  MeasureIntegralAlmostEquality MeasureIntegralAbsolute MeasureIntegralComparison MeasureAbsoluteSummability
  FiniteMeasureBoundedNorm ExtendedRealOrderTopology ExtendedRealPartial SummableRealFunctionUP
  PartialFunctionUP PartialZeroExtension PartialExtendedOrderLoci PartialAbsolutePartsGraph.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetResidualIntegral.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (G C : set X).
Variable f : X -> R.
Local Notation good := (measure_restrict mu G).
Local Notation residual := (measure_restrict mu (~` G)).
Local Notation cut := (measure_restrict residual C).
Local Notation F := (real_total_integrand f).

Theorem mk2_9_18_residual_integral_bound (a b mass M : R) :
  is_measure mu -> measure_measurable mu G -> measure_measurable mu C -> residual C = mass%:E ->
  is_measure_integral mu F a%:E -> is_measure_integral good F b%:E ->
  measure_almost_everywhere residual [set x | (~ C x -> f x = 0) /\ (C x -> `|f x| <= M)] ->
  `|a-b| <= M*mass.
Proof.
move=> measure_mu measurable_G measurable_C finite_mass full_integral good_integral supported.
have measure_res := measure_restrict_is_measure measure_mu (~` G).
have measure_cut := measure_restrict_is_measure measure_res C.
have measured_cut : measure_measurable residual C := measure_restrict_measurable (~` G) measurable_C.
have cut_mass : cut setT = mass%:E by rewrite /measure_restrict setIT.
pose cst := real_total_integrand (fun _ : X => M).
have const_integral : is_measure_integral cut cst (M*mass)%:E.
  apply: (@measure_integral_graph_equivalent R X cut _ _ _ _
    (@finite_measure_constant_integral R X cut measure_cut mass M cut_mass))=> x y.
  by rewrite real_total_integrand_graph.
have measured_res := measurable_function_for_restricted_measure measure_mu (~` G) full_integral.1.
have measured_f := measurable_function_for_restricted_measure measure_res C measured_res.
have dominated : measure_almost_everywhere cut
    (partial_extended_le_locus (partial_extended_function_absolute_value F) cst).
  apply/(restricted_almost_everywhere_iff residual C).
  apply: (measure_almost_everywhere_mono measure_res _ supported)=> x [_ bound] Cx.
  exists (`|f x|)%:E, M%:E; split.
  - exists (f x)%:E; split; first by rewrite real_total_integrand_graph.
    by rewrite abse_EFin.
  by split; [rewrite /cst real_total_integrand_graph|rewrite lee_fin; exact: bound].
have const_summable : is_measure_summable cut cst by exists (M*mass).
have [[c c_integral] _] := measure_dominated_summable measure_cut measured_f const_summable dominated.
have [d [abs_integral abs_bound]] := measure_integral_absolute_bound measure_cut c_integral.
have maj := le_trans abs_bound (measure_integral_monotone measure_cut abs_integral const_integral dominated).
rewrite abse_EFin lee_fin in maj.
have ext_c := (@restricted_integral_zero_extension_iff R X residual measure_res C F c%:E measured_cut).1 c_integral.
have same : measure_almost_equal residual (partial_function_zero_extension 0%E C F) F.
  apply: (measure_almost_everywhere_mono measure_res _ supported)=> x [off _].
  exists (f x)%:E; split; last by rewrite real_total_integrand_graph.
  case: (pselect (C x))=> outside.
  - by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
  by rewrite partial_function_zero_extension_off // off.
have res_integral := measure_integral_almost_equal measure_res ext_c same.
have good_part := (@restricted_integral_zero_extension_iff R X mu measure_mu G F b%:E measurable_G).1 good_integral.
have res_part := (@restricted_integral_zero_extension_iff R X mu measure_mu (~` G) F c%:E
  (measure_measurable_complement measurable_G)).1 res_integral.
have together : is_measure_integral mu F (b+c)%:E.
  apply: (@measure_integral_measurable_split R X mu measure_mu G F _ measurable_G).2.
  have add : extended_add b%:E c%:E = Some (b+c)%:E by [].
  exists b%:E, c%:E; exact: (conj good_part (conj res_part add)).
have joined := EFin_inj (measure_integral_unique full_integral together).
have -> : a-b = c by rewrite joined addrAC subrr add0r.
exact: maj.
Qed.

End DecaySheetResidualIntegral.
