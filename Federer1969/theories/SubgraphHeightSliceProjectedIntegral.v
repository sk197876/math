(** Federer (1969), 4.5.9 (13), p. 489. For the signed test identity,
    pass from the compact cylinder tests to the projected pairing
    in (7) and the unweighted integral of the level-set boundaries. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms CurrentDomain CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion
  MultivectorDualSealed NormalTopSlab NormalTopSlabForm NormalTopForms
  NormalTopStatement NormalTopBoundaryValue NormalTopPullbackField
  NormalTopCoefficient
  NormalTopCutoff NormalTopCutoffLifts NormalTopCylinderLimit
  MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  MeasureAbsoluteSummability PartialFunctionUP PartialFunctionBasic
  PartialExtendedOrderLoci
  PartialAbsolutePartsGraph MeasureIntegralAbsolute
  SummableRealFunctionUP SummableRealArithmetic SlicePropertiesFlatSummable
  EuclideanLebesgueDimensions CurrentSliceFlatLength
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum RadonMeasureUP
  ExtendedLowerLimitUP ExtendedLowerLimit TotalExtendedLowerLimit
  ExtendedRealOrderTopology
  SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphBoundaryProjectedAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightSliceProjectedIntegral.
Variable R : realType.
Local Notation Y := (R_n R 1).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (euclidean_lebesgue_is_measure R 1).
Local Notation beta j y := (@normal_top_cutoff R j.+1 (y ord0)).

(** Source for [subgraph_height_signed_cutoff_integral_limit]:
    the signed integrals in Federer 4.5.9 (13), p. 489, pass to the
    limit under the scalar height cutoffs of 4.5.8, p. 481, by
    dominated convergence (2.4.9, p. 85). *)
Lemma subgraph_height_signed_cutoff_integral_limit
    (a : Y -> R) (u : nat -> R) (b : R) :
  is_measure_integral Leb (real_total_integrand a) b%:E ->
  (forall j, is_measure_integral Leb (real_total_integrand
    (fun y : Y => beta j y * a y)) (u j)%:E) ->
  extended_order_limit (fun j => (u j)%:E) b%:E.
Proof.
move=> hA hU.
apply: (@real_pointwise_dominated_known_integral_limit R Y Leb hLeb
  (fun j (y : Y) => beta j y * a y) a (fun y => `|a y|) u b) => //.
- exact: (summable_real_absolute hLeb (ex_intro _ b hA)).
- move=> j y; have /andP [h0 h1] := @normal_top_cutoff_range R j.+1 (y ord0).
  rewrite normrM (ger0_norm h0) -[X in _ <= X]mul1r.
  exact: (@ler_wpM2r R `|a y| (normr_ge0 _) _ _ h1).
- move=> y; apply: normal_top_eventual_limit.
  have [J hJ] := @normal_top_cutoff_eventually R (y ord0).
  exists J => j hj; by rewrite (hJ _ (leq_trans hj (leqnSn j))) mul1r.
Qed.

(** Source for [subgraph_height_cutoff_action_summable]: the
    mass formula in Federer 4.5.9 (13), p. 489, gives an integrable
    bound for the signed level actions. Their measurability follows
    from the compact test integrals and 2.3.2(6), p. 74. *)
Lemma subgraph_height_cutoff_action_summable (a : Y -> R)
    (H : Y -> extended_real_line R) :
  (forall j, is_measure_measurable_function Leb (real_total_integrand
    (fun y : Y => beta j y * a y))) ->
  is_measure_summable Leb (partial_function_total H) ->
  measure_almost_everywhere Leb [set y | ((`|a y|)%:E <= H y)%E] ->
  is_measure_summable Leb (real_total_integrand a).
Proof.
move=> hWeighted hH hBound.
pose F j (y : Y) := (beta j y * a y)%:E.
have hEq : total_extended_lower_limit F = fun y => (a y)%:E.
  apply: funext => y; rewrite /total_extended_lower_limit.
  apply: (extended_lower_limit_unique (extended_lower_limit_laws _)).
  have [J hJ] := @normal_top_cutoff_eventually R (y ord0).
  have hTail j : (J <= j)%N -> F j y = (a y)%:E.
    by move=> hj; rewrite /F (hJ _ (leq_trans hj (leqnSn j))) mul1r.
  constructor.
  - move=> b [K hK].
    have hb := hK (maxn J K) (leq_maxr _ _).
    by rewrite (hTail _ (leq_maxl _ _)) in hb.
  - move=> b hb; apply: hb; exists J => j hj; by rewrite hTail.
have hMeas : is_measure_measurable_function Leb (real_total_integrand a).
  rewrite slice_real_total_integrandE -hEq.
  apply: (total_extended_lower_limit_measurable hLeb) => j.
  by rewrite -slice_real_total_integrandE; exact: hWeighted.
have hD : measure_almost_everywhere Leb (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand a))
    (partial_function_total H)).
  apply: (measure_almost_everywhere_mono hLeb _ hBound) => y hy.
  exists ((`|a y|)%:E), (H y); split.
  - exists (a y)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  - by split.
exact: (measure_dominated_summable hLeb hMeas hH hD).1.
Qed.

Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R n).
Local Notation ZT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation CX := (@current_space R h2 N setT hU d).
Local Notation cvX := (@current_value R h2 N setT hU d).
Local Notation cvZ := (@current_value R h2 n setT hV d).
Local Notation DT := (@current_test_space R h2 n setT hV d).
Local Notation UT := (current_domain R N setT).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation Q f := (@normal_top_last_current R h2 d (S f)).
Local Notation var Q := (@normal_top_variation R h2 n d Q).
Local Notation field := (@normal_top_pullback_field R h2 n d).
Local Notation theta := (@normal_top_theta R h2 d).
Local Notation rep :=
  (@is_integration_representable_current R h2 N d setT hU).

(** Source for [subgraph_height_projected_signed_cutoff_limit]:
    on the ambient side, (7) and the cylinder cutoff limit of 4.5.8
    give exactly the negative base boundary action in the computation
    of Federer 4.5.9 (13), p. 489. *)
Lemma subgraph_height_projected_signed_cutoff_limit
    (f : Z -> R) (T : C) (psi : DT) :
  @subgraph_current_hypotheses R h2 n T f -> rep (Q f) ->
  @is_radon_measure R ZT (normal_top_image (var (Q f))) ->
  extended_order_limit (fun j => (cvX (Q f) (theta psi j))%:E)
    (- cvZ (bd T) psi)%:E.
Proof.
move=> hHyp hQ hRadon.
have [B [_ hBound]] := @normal_top_pullback_field_bounded R h2 d psi.
pose c j (x : UT) := normal_top_slab_cutoff j.+1 (set_val x).
have hVal j (x : UT) :
    @current_test_value R h2 N setT hU d (theta psi j) (set_val x) =
      c j x *: field psi x.
  have [h _ _] := @normal_top_cutoff_test_values R h2 d psi j x.
  exact: h.
have hRange j x : `|c j x| <= 1.
  have /andP [h0 h1] := @normal_top_cutoff_range R j.+1
    (@normal_top_height R n (set_val x)).
  by rewrite /c /normal_top_slab_cutoff (ger0_norm h0).
have hEventually x : exists J, forall j, (J <= j)%N -> c j x = 1.
  have [J hJ] := @normal_top_cutoff_eventually R
    (@normal_top_height R n (set_val x)).
  exists J => j hj; apply: hJ; exact: leq_trans hj (leqnSn j).
have h7 := @federer_4_5_9_7 R h2 d f T hHyp psi.
have hL := @normal_top_cutoff_limit R h2 n d (Q f) hQ hRadon
  (field psi) (@normal_top_pullback_support R h2 n d psi) B
  (@normal_top_pullback_support_compact R h2 n d psi)
  (@normal_top_pullback_field_continuous R h2 n d psi) hBound
  (@normal_top_pullback_field_zero R h2 n d psi) (theta psi) c
  1 1 _ ler01 hVal hRange hEventually h7.
by rewrite mul1r in hL.
Qed.

(** Source for [subgraph_height_projected_signed_integral]: the first
    conclusion of Federer 4.5.9 (13), p. 489, follows from (7), (12)
    and 4.3.2(1). The inputs are the summable signed level-set test
    action and its exact weighted integrals on the compact cylinders. *)
Theorem subgraph_height_projected_signed_integral (f : Z -> R) (T : C)
    (psi : DT) (a : Y -> R) :
  @subgraph_current_hypotheses R h2 n T f -> rep (Q f) ->
  @is_radon_measure R ZT (normal_top_image (var (Q f))) ->
  is_measure_summable Leb (real_total_integrand a) ->
  (forall j, is_measure_integral Leb (real_total_integrand
    (fun y : Y => beta j y * (- a y))) (cvX (Q f) (theta psi j))%:E) ->
  is_measure_integral Leb (real_total_integrand a) (cvZ (bd T) psi)%:E.
Proof.
move=> hHyp hQ hR [b hA] hCyl.
have hMinus : is_measure_integral Leb (real_total_integrand (fun y => - a y))
    (- b)%:E.
  have h := @real_total_integral_scale R Y Leb hLeb a b (-1 : R) hA.
  have e : (fun y => (-1 : R) * a y) = (fun y => - a y).
    by apply: funext => y; rewrite mulN1r.
  by rewrite e mulN1r in h.
have hLevel := subgraph_height_signed_cutoff_integral_limit hMinus hCyl.
have hAmbient := @subgraph_height_projected_signed_cutoff_limit f T
  psi hHyp hQ hR.
have e := EFin_inj (extended_order_limit_unique hLevel hAmbient).
by rewrite (oppr_inj e) in hA.
Qed.
End SubgraphHeightSliceProjectedIntegral.
