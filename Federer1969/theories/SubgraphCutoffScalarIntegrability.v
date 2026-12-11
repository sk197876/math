(** Federer (1969), 4.5.9 (6), pp. 488–489. A compact base test
    coefficient times a bounded continuous function of the measurable
    height is Lebesgue summable. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  AlternatingForms CurrentCoefficientNorms CurrentSpaces NormalTopCoefficient
  SmoothTestEvaluation DistributionVariationDomain
  DistributionSubspaceTestValues
  CompactContinuousVectorFields CompactSupportFunctionUP
  CompactSupportUniformBound IsotropyGroupTopology
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner
  EuclideanRadonNormPresentation
  RadonCompactScalarIntegral ScalarApproximateTargetTopology
  MeasurableFunctionUP MeasurableTotalBasic BorelFunctionBasic
  RealTotalMeasurabilityProjection MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP SummableRealFunctionUP TotalLoneSummability
  TotalScalarLpUP TotalScalarPairing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCutoffScalarIntegrability.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation A := (A_m Z R^o n).
Local Notation NA := (@current_form_comass R h2 n n).
Local Notation hNA := (@current_form_comass_real_norm R h2 n n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation E := (@current_smooth_space R h2 n setT hV n).
Local Notation ev := (@current_smooth_value R h2 n setT hV n).
Local Notation hE := (@current_smooth_space_laws R h2 n setT hV n).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation VT := (set_type (setT : set ZT)).
Local Notation dvalues := (@distribution_domain_values R ZT setT A DT
  (smooth_test_values_hom hE)).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation SR := (real_norm_metric_space (@scalar_absolute_value_norm R)).

(** Source for [subgraph_cutoff_coefficient_compactly_supported]: the
    scalar coefficient of a test in 4.5.8, p. 482, is continuous and
    vanishes off the compact carrier of the test as in 4.1.1,
    pp. 344–345. Used in the weighted tests of 4.5.9 (6), pp. 488–489. *)
Lemma subgraph_cutoff_coefficient_compactly_supported (phi : DT) :
  @compactly_supported_continuous_functions R ZT (coef phi).
Proof.
have hField := @smooth_test_original_continuous_field R Z A NZ NA
  hNZ hNA setT E ev hE phi.
pose a x := NA (dvalues phi x).
have hNorm := @compact_continuous_vector_field_norm R VT A NA hNA
  (dvalues phi) hField.
pose B := (@set_val ZT setT) @` real_function_support a.
have hB : @compact ZT B := continuous_compact
  (continuous_subspaceT (@set_type_val_continuous ZT setT)) hNorm.2.
have hClosed : @closed ZT B := compact_closed (@metric_hausdorff R ZT) hB.
have hOff x : ~ B x -> coef phi x = 0.
  move=> hx; apply: normal_top_coefficient_support => hPoint.
  apply: hx; by exists (@normal_top_point R n x).
split; first exact: normal_top_coefficient_continuous.
exact: real_function_compact_support_in_closed_set hB hClosed hOff.
Qed.

(** Source for [subgraph_cutoff_coefficient_compact_bound]: the same
    coefficient used in the tests of Federer 4.5.9 (6), pp. 488–489,
    vanishes outside a compact base set and has a finite absolute bound.
    Supporting lemma. *)
Lemma subgraph_cutoff_coefficient_compact_bound (phi : DT) :
  exists (B : set ZT) (M : R),
    [/\ compact B, 0 <= M, (forall x, `|coef phi x| <= M) &
      forall x, ~ B x -> coef phi x = 0].
Proof.
have hCoeff := subgraph_cutoff_coefficient_compactly_supported phi.
have [M [hM hBound]] := compact_support_uniform_bound hCoeff.
exists (@real_function_support R ZT (coef phi)), M.
split; [exact: hCoeff.2 | exact: hM | exact: hBound |].
exact: real_function_zero_off_support.
Qed.

(** Source for [subgraph_cutoff_scalar_integrable]: the signed
    integrals of the weighted tests in Federer 4.5.9 (6), pp. 488–489,
    exist by compact summability in 2.5.13, p. 106, and the bounded
    factor form of Hölder's inequality in 2.5.7, p. 99. *)
Lemma subgraph_cutoff_scalar_integrable (phi : DT) (f : Z -> R)
    (k : R -> R) (M : R) :
  is_measure_measurable_function Leb (real_total_integrand f) ->
  continuous (k : real_line_metric R -> real_line_metric R) ->
  0 <= M -> (forall r, `|k r| <= M) ->
  exists a : R, is_measure_integral Leb
    (real_total_integrand (fun x => k (f x) * coef phi x)) a%:E.
Proof.
move=> hf hk hM hBound.
have hRadon := euclidean_radon_norm_presentation hm
  (@euclidean_lebesgue_radon R n).
have hCoef := subgraph_cutoff_coefficient_compactly_supported phi.
have hSumm := @radon_compact_summability R ZT Leb hm hRadon _ hCoef.
have hL := @summable_real_total_lone R ZT Leb hm (coef phi) hSumm.
have hF := @real_total_measurability_projection R ZT Leb hm f hf.
have hK : continuous (fun r : real_line_metric R => (k r : SR)).
  move=> r; exact: (continuous_comp (hk r)
    (@real_scalar_norm_identity_continuous R (k r))).
pose g x := k (f x).
have hg : is_measure_measurable_function Leb (total_scalar_function g).
  exact: (@measurable_total_borel_postcomposition R ZT (real_line_metric R)
    SR Leb hm f (fun r => (k r : SR)) hF (continuous_borel_function hK)).
have hG : measure_almost_everywhere Leb [set x : ZT | `|g x| <= M].
  apply: (@measure_almost_everywhere_mono R ZT Leb hm setT _ _
    (measure_almost_everywhere_true hm)) => x _.
  exact: hBound.
have [a [hInt _]] := @total_scalar_pairing_bounded_factor R ZT Leb hm
  (coef phi) g M hL hg hM hG.
exists a.
have eProduct : (fun x => coef phi x * g x) = fun x => g x * coef phi x.
  by apply: funext => x; rewrite mulrC.
by rewrite eProduct in hInt.
Qed.

End SubgraphCutoffScalarIntegrability.
