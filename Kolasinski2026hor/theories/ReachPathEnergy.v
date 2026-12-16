(** MK2, Corollary 3.17. Identify the length with the
    integral of the norm of the actual velocity and apply
    Schwarz's inequality on the parameter interval. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology normedtype.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormMetricContinuity
  RealMetricBackground CurveVariationUP LipschitzCurveVariation LipschitzUP
  LipschitzCurveAbsoluteContinuity EuclideanCurveAreaFormula EuclideanCurveSpeedMeasure
  NormedCurveDerivativeUP NormedCurveDerivativeIntegrands MeasureAlmostUP MeasureAlmostBasic
  LebesgueScalarMeasure EuclideanLebesgueBoxes PartialFunctionBasic
  SummableRealFunctionUP BorelFunctionBasic TopologicalBorel MeasureUP MeasureRestriction MeasureIntegralUP
  RestrictedIntegralIdentity RestrictedAlmostEverywhere
  MeasureIntegralAlmostEquality MeasurableFunctionUP MeasurableTotalBasic
  RestrictedFunctionMeasurability LocalUniquenessExample ProbabilityConstantIntegral
  TotalScalarLpUP TotalScalarMeasurability FiniteMeasureEssentialBoundIntegrable
  NormedDerivativeBounds.
From MK2 Require Import ReachLengthEnergy ReachPathSpeed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachPathEnergy.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hX).
Local Notation G := (inner_norm_real_norm hX).
Local Notation U := (real_line_metric R).
Local Notation X := (inner_metric_space hX).
Local Notation V := (real_norm_metric_space G).
Local Notation S := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation B := (`[0,1] : set U).
Local Notation nu := (measure_restrict mu B).
Local Notation hmu := (@lebesgue_scalar_is_measure R).
Local Notation hnu := (measure_restrict_is_measure hmu B).
Local Notation Integral F z := (is_measure_integral nu (real_total_integrand F) z%:E).

Lemma mk2_lipschitz_path_length_integral (f : U -> X) (v : U -> V) L :
  @is_metric_lipschitz_bound R [the metricType R of U] [the metricType R of X] setT f L ->
  measure_almost_everywhere mu [set t | has_normed_curve_derivative N f t (v t)] ->
  Integral (fun t=>N (v t)) (fine (curve_variation f 0 1)).
Proof.
move=> hLip hDer.
have hAC := metric_lipschitz_curve_locally_absolute_continuous hLip.
have hB := @lebesgue_scalar_segment_measurable R 0 1.
have hInt := euclidean_curve_speed_subset_integral hAC hB.
rewrite (euclidean_curve_speed_measure_interval hAC (@ltr01 R)) in hInt.
have hFin : (curve_variation f 0 1 < +oo)%E.
  have h := @lipschitz_curve_variation_bound R [the metricType R of X] f L 0 1
    (fun s t=>hLip.2 s t Logic.I Logic.I).
  exact: le_lt_trans h (ltry _).
have hLen : (fine (curve_variation f 0 1))%:E = curve_variation f 0 1.
  have hNonnegative := @curve_variation_nonnegative R [the metricType R of X] f 0 1 (@ler01 R).
  by case: (curve_variation f 0 1) hFin hNonnegative=> //=; rewrite ?ltxx ?leNye.
rewrite -hLen in hInt.
have hI := (@restricted_integral_zero_extension_iff R U mu hmu B _ _ hB).2 hInt.
apply: (measure_integral_almost_equal hnu hI).
have hA := almost_everywhere_for_restricted_measure hmu B hDer.
apply: (measure_almost_everywhere_mono hnu _ hA)=> t ht.
exists (N (v t))%:E; split; last exact/real_total_integrand_graph.
apply/normed_curve_norm_derivative_integrand_graph.
by exists (v t).
Qed.

Lemma mk2_path_energy_at_least_length_squared (f : U -> X) (v : U -> V) L e :
  @is_metric_lipschitz_bound R [the metricType R of U] [the metricType R of X] setT f L ->
  is_measure_measurable_function mu (partial_function_total v) ->
  measure_almost_everywhere mu [set t | has_normed_curve_derivative N f t (v t)] ->
  Integral (fun t=>(N (v t))^+2) e ->
  (fine (curve_variation f 0 1))^+2 <= e.
Proof.
move=> hLip hM hDer hE.
have hMass : nu setT = 1%E.
  by rewrite /measure_restrict setIT lebesgue_scalar_segment ?subr0 ?ler01.
have hSpeed : continuous (fun z : V => (N z : S)).
  move=> z; exact: continuous_comp (@real_norm_metric_norm_continuous R _ N G z)
    (@scalar_line_to_norm_continuous R (N z)).
have hMS := measurable_total_borel_postcomposition hmu hM (continuous_borel_function hSpeed).
have hMS' := measurable_function_for_restricted_measure hmu B hMS.
have hLen := mk2_lipschitz_path_length_integral hLip hDer.
exact: (mk2_path_schwarz hnu hMass (fun t=>inner_norm_nonnegative hX (v t)) hMS' hLen hE).2.
Qed.
Lemma mk2_lipschitz_path_energy_exists (f : U -> X) (v : U -> V) L :
  @is_metric_lipschitz_bound R [the metricType R of U] [the metricType R of X] setT f L ->
  is_measure_measurable_function mu (partial_function_total v) ->
  measure_almost_everywhere mu [set t | has_normed_curve_derivative N f t (v t)] ->
  exists e : R, Integral (fun t=>(N (v t))^+2) e.
Proof.
move=> hLip hM hDer.
have hMass : nu setT = 1%E.
  by rewrite /measure_restrict setIT lebesgue_scalar_segment ?subr0 ?ler01.
have hSpeed : continuous (fun z : V => (N z : S)).
  move=> z; exact: continuous_comp (@real_norm_metric_norm_continuous R _ N G z)
    (@scalar_line_to_norm_continuous R (N z)).
have hMS := measurable_total_borel_postcomposition hmu hM (continuous_borel_function hSpeed).
have hMS' := measurable_function_for_restricted_measure hmu B hMS.
have hSq : is_measure_measurable_function nu (total_scalar_function (fun t=>(N (v t))^+2)).
  apply: (@total_scalar_continuous_operation R U nu hnu (fun t=>N (v t))
    (fun z:U=>z^+2) _ hMS').
  change (continuous (fun z:R^o=>z^+2)).
  have -> : (fun z : R^o=>z^+2)=(fun z:R^o=>z*z).
    by apply: funext=> z; rewrite expr2.
  move=> z; apply: cvgM; exact: cvg_id.
have hDer' := almost_everywhere_for_restricted_measure hmu B hDer.
have hL := hLip.1.
have hB : measure_almost_everywhere nu [set t | `|(N (v t))^+2| <= L^+2].
  apply: (measure_almost_everywhere_mono hnu _ hDer')=> t ht.
  have he := @normed_curve_derivative_lipschitz_bound R _ N G f L t (v t)
    (fun s t=>hLip.2 s t Logic.I Logic.I) ht.
  change (is_true (`|(N (v t))^+2| <= L^+2)).
  by rewrite ger0_norm ?exprn_ge0 ?inner_norm_nonnegative // ler_pXn2r ?nnegrE
    ?inner_norm_nonnegative.
have hFin : (nu setT < +oo)%E by rewrite hMass; exact: ltry.
exact: (@finite_measure_essentially_bounded_summable R U nu (fun t=>(N (v t))^+2)
  (L^+2) hnu hFin (exprn_ge0 2 hL) hSq hB).
Qed.

Lemma mk2_constant_path_energy (v : U -> V) d :
  measure_almost_everywhere_on mu (`]0,1[ : set U) [set t | N (v t)=d] ->
  Integral (fun t=>(N (v t))^+2) (d^+2).
Proof.
move=> hD.
have hMass : nu setT = 1%E.
  by rewrite /measure_restrict setIT lebesgue_scalar_segment ?subr0 ?ler01.
have hI := probability_constant_integral hnu (d^+2) hMass.
have hAE : measure_almost_everywhere nu [set t | N (v t)=d].
  have hEndpoints := measure_null_union hmu (lebesgue_scalar_singleton (0:R))
    (lebesgue_scalar_singleton (1:R)).
  apply: (@measure_null_subset R U mu hmu _ _ _
    (measure_null_union hmu hD hEndpoints))=> t [ht hNot].
  case: (pselect (t=0))=> he; first by right; left.
  case: (pselect (t = 1))=> he'; first by right; right.
  left; split; last exact hNot.
  move: ht; rewrite /= !in_itv /= => /andP [ht0 ht1].
  rewrite !lt_neqAle ht0 ht1 !andbT.
  by apply/andP; split; apply/eqP=> h; [apply: he; symmetry|apply: he'].
apply: (measure_integral_almost_equal hnu hI).
apply: (measure_almost_everywhere_mono hnu _ hAE)=> t ht.
exists (d^+2)%:E; split; first by [].
apply/real_total_integrand_graph.
by change (N (v t)=d) in ht; rewrite ht.
Qed.
End ReachPathEnergy.
