(** Federer (1969), 4.3.11, p. 448: measurability of the integral
    flat distance for the ordinary integral in 4.3.9(3), p. 445.
    Pass from the approximants of 4.1.24, p. 380, by the slice
    mass bound of 4.3.2(2), pp. 438–439. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology ring.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet RealMetricBackground
  LipschitzUP LipschitzBasic CurrentSpaces CurrentMassSealed CurrentMassBasic
  NormalCurrentsUP FlatCurrentsUP RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentAlgebra RectifiableCurrentNegate RectifiableCurrentWitnesses
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentGroupSpaces IntegralFlatCurrentMetric
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureSubsetIntegral PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionality PartialZeroExtension PartialZeroExtensionLaws
  MeasureStepIntegralIdentification MeasurableFunctionUP MeasurableAlmostModification
  MeasurableTotalBasic MeasurableTotalLimits MeasurableRealEmbedding BorelFunctionBasic ExtendedRealOrderTopology
  MetricPairDistance GeometricErrorBudget VectorDaniellPairingMeasurability
  MapSliceDefinition MapSliceSliceLaws MapSliceContinuity SlicePropertiesFlat SlicePropertiesMass
  SliceIntegralGauge SliceIntegralGaugeMaps SliceIntegralExactSlices
  SliceIntegralErrorLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralGaugeLimit.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation p := (k+n)%N.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation ST := (real_line_metric R).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation M d := (@CurrentMass.value R h2 N d U hU).
Local Notation Flat := (@is_flat_current R h2 N p U hU).
Local Notation FlatK := (@is_flat_current_supported_in R h2 N p U hU K).
Local Notation Rect d := (@is_rectifiable_current_supported_in R h2 N d U hU K).
Local Notation IFlat := (@is_integral_flat_current_supported_in R h2 N U hU k K).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation Gauge := (@slice_integral_gauge R h2 N k U hU K).
Local Notation G := (@integral_flat_current_metric R h2 N k U hU K).
Local Notation inc := (@integral_flat_current_inclusion R h2 N k U hU K).
Local Notation Slice f hf S hS y := (@map_slice R h2 N n k U hU f hf S hS y).
Local Notation Approx := (@is_rectifiable_image_approximant R h2 N p U hU K).
Variables f g : X -> Y.
Hypotheses (hf : @is_locally_metric_lipschitz R XT YT U f)
  (hg : @is_locally_metric_lipschitz R XT YT U g).
Variables Lf Lg : R.
Hypotheses (hLf : @is_least_metric_lipschitz_constant R XT YT (smooth_compact_carrier K) f Lf)
  (hLg : @is_least_metric_lipschitz_constant R XT YT (smooth_compact_carrier K) g Lg).

Hypothesis hApproximant : forall (Q : C p) (hQ : Flat Q), Approx Q ->
  is_measure_measurable_function Leb
    (partial_function_total (fun y : YT => (fine (Gauge (Slice g hg Q hQ y-Slice f hf Q hQ y)) : ST))).

(** Source for [slice_integral_gauge_difference_measurable_limit]: the
    upper mass bounds of 4.3.2(2), pp. 438–439, give vanishing errors.
    Apply the almost-everywhere limit property of 2.3.2(6), pp. 73–74. *)
Theorem slice_integral_gauge_difference_measurable_limit (T : C p) (hT : Flat T) :
  Rect p T -> @is_measure_measurable_function R YT (extended_real_line R) Leb
    (partial_function_total (fun y : YT => (Gauge (Slice g hg T hT y-Slice f hf T hT y) : extended_real_line R))).
Proof.
move=> hTR.
pose eps j := geometric_error_budget (2:R) j.
have hEps j : 0 < eps j := geometric_error_budget_positive j (@ltr0n R 2).
have hChoice j : exists Q : C p, Approx Q /\ (M p (T-Q)< (eps j)%:E)%E := hTR (eps j) (hEps j).
have [Q hQ] := choice hChoice.
have hQnorm j := rectifiable_image_approximant_normal_supported (hQ j).1.
have hQflat j : Flat (Q j) := ex_intro _ K (map_slice_normal_flat (hQnorm j)).
have hTK : FlatK T := rectifiable_current_flat_supported hTR.
pose E j := T-Q j.
have hEK j : FlatK (E j) := slice_flat_subtract hTK (hQnorm j).
have hEF j : Flat (E j) := ex_intro _ K (hEK j).
have hER j : Rect p (E j) := rectifiable_current_add hTR
  (rectifiable_current_negate (rectifiable_image_approximant_is_rectifiable (hQ j).1)).
have hEM j : (M p (E j) < +oo)%E := lt_trans (hQ j).2 (ltry _).
have hControl (F : X -> Y) (hLocal : @is_locally_metric_lipschitz R XT YT U F) (L : R)
    (hLeast : @is_least_metric_lipschitz_constant R XT YT (smooth_compact_carrier K) F L) :
  (forall j, measure_almost_everywhere Leb [set y |
    [ /\ IFlat (Slice F hLocal T hT y), IFlat (Slice F hLocal (Q j) (hQflat j) y) &
      (Gauge (Slice F hLocal T hT y-Slice F hLocal (Q j) (hQflat j) y)
        <= M k (Slice F hLocal (E j) (hEF j) y))%E]]) /\
  measure_almost_everywhere Leb [set y | forall e : R, 0 < e -> exists J, forall j,
    (J<=j)%N -> (M k (Slice F hLocal (E j) (hEF j) y) <= e%:E)%E].
  split.
  - move=> j.
    have hAT := @slice_rectifiable_exact_index R h2 N n k U hU F hLocal K L hLeast T hT hTR.
    have hAQ := @slice_rectifiable_exact_index R h2 N n k U hU F hLocal K L hLeast
      (Q j) (hQflat j) (rectifiable_image_approximant_is_rectifiable (hQ j).1).
    have hAE := @slice_rectifiable_exact_index R h2 N n k U hU F hLocal K L hLeast (E j) (hEF j) (hER j).
    apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb hAT
      (measure_almost_everywhere_and hLeb hAQ hAE))).
    move=> y [[hTA hTS] [[hQA hQS] [_ hES]]]; split.
    + exact: rectifiable_current_is_integral_flat_supported hTS.
    + exact: rectifiable_current_is_integral_flat_supported hQS.
    have hDiff : E j = -1*:Q j+T by rewrite /E scaleN1r addrC.
    have hAt := @slice_at_linear R h2 N n U hU F hLocal k (-1) (Q j) T (E j) (hQflat j) hT (hEF j)
      y _ _ hDiff hQA hTA.
    have eS := map_slice_at_eq hAt.
    rewrite scaleN1r addrC in eS.
    by rewrite -eS; exact: slice_integral_gauge_rectifiable_mass hES.
  pose V j y := M k (Slice F hLocal (E j) (hEF j) y).
  have hL : 0 <= L ^+ n := exprn_ge0 _ (least_metric_lipschitz_bound hLeast).1.
  apply: (@slice_upper_error_geometric_limit R YT Leb hLeb V _ hL (fun j y => current_mass_nonnegative _)).
  move=> j.
  have h := @slice_mass_upper_integral R h2 N n k U hU F hLocal K L hLeast
    (E j) (hEK j) (hEM j) (hEF j).
  have eU : partial_function_zero_extension (0 : extended_real_line R) setT (partial_function_total (V j)) =
      partial_function_total (V j).
    apply: partial_function_graph_extensionality=> y v; exact: partial_zero_extension_whole_graph.
  change (is_true (measure_subset_upper_integral Leb setT
    (partial_function_total (V j)) <= (L^+n)%:E * M p (E j))%E) in h.
  rewrite /measure_subset_upper_integral eU in h.
  apply: le_trans h _; rewrite EFinM.
  apply: lee_wpmul2l; first by rewrite lee_fin.
  exact: ltW (hQ j).2.
have [hF hF0] := @hControl f hf Lf hLf.
have [hG hG0] := @hControl g hg Lg hLg.
have hAll := measure_almost_everywhere_countable hLeb (countableP [set: nat])
  (fun j (_ : True) => measure_almost_everywhere_and hLeb (hF j) (hG j)).
have hWhole := measure_almost_everywhere_and hLeb hAll (measure_almost_everywhere_and hLeb hF0 hG0).
pose S j (y : YT) : ST := fine (Gauge (Slice g hg (Q j) (hQflat j) y-Slice f hf (Q j) (hQflat j) y)).
pose D (y : YT) : ST := fine (Gauge (Slice g hg T hT y-Slice f hf T hT y)).
have hD : is_measure_measurable_function Leb (partial_function_total D).
  apply: (@measurable_total_functions_almost_limit R YT ST Leb hLeb S D _ _ hWhole).
  - move=> j; exact: (@hApproximant (Q j) (hQflat j) (hQ j).1).
  move=> y [hEvery [hSmallF hSmallG]]; apply: real_line_cvg_eps=> eta heta.
  have hEta : 0 < eta/3 by rewrite divr_gt0 // ltr0n.
  have [i hi] := hSmallF (eta/3) hEta.
  have [l hl] := hSmallG (eta/3) hEta.
  exists (maxn i l)=> j hj.
  have [[hTF hQF hBF] [hTG hQG hBG]] := hEvery j Logic.I.
  have hChange := @slice_integral_gauge_pair_change R h2 N k U hU K _ _ _ _ hTG hTF hQG hQF.
  have hB := le_trans hChange (leeD (le_trans hBG (hl j (leq_trans (leq_maxr _ _) hj)))
    (le_trans hBF (hi j (leq_trans (leq_maxl _ _) hj)))).
  rewrite -EFinD lee_fin in hB.
  rewrite distrC; apply: le_lt_trans hB _.
  have h3 : eta*3 = eta+(eta+eta) by ring.
  by rewrite -mulrDl ltr_pdivrMr ?ltr0n // h3 ltrDr.
have hEmbed := @measurable_total_borel_postcomposition R YT ST (extended_real_line R)
  Leb hLeb D (fun r => r%:E) hD (continuous_borel_function (@real_extended_embedding_continuous R)).
have eD : (fun y : YT => (D y)%:E) = (fun y : YT => Gauge (Slice g hg T hT y-Slice f hf T hT y)).
  by apply: funext=> y; rewrite /D slice_integral_gauge_real_value.
by rewrite eD in hEmbed.
Qed.
End SliceIntegralGaugeLimit.
