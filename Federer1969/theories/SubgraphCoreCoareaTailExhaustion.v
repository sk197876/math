(** Federer (1969), 4.5.9 (3), p. 494. Smooth compact localization
    gives the approximate-limit conclusion on each member of a
    countable base exhaustion. The premise is the full statement of
    (15) for the actual localized currents. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed NormalTopCoefficient
  SmoothCompactCutoffUP CompactSupportFunctionUP
  MetricClosedBalls EuclideanNormClosedBalls HausdorffMeasure
  RectifiableSetUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureIntegralUP PartialFunctionBasic TopologicalBorel LebesgueScalarMeasure
  SubgraphCurrentHead SubgraphCurrentStatement
  SubgraphCoreCoareaTailCompact SubgraphCoreCoareaTailNull
  SubgraphCoreGapVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreCoareaTailExhaustion.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Hypothesis hCovers : forall k, exists c,
  @subgraph_core_coarea_tail_perimeter_cover_law R h2 k c.
Variable d : nat.
Local Notation n := d.+1.
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hP).
Local Notation EZ := (real_norm_metric_space (inner_norm_real_norm hP)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation rep := (@is_integration_representable_current R h2 n d setT hV).
Local Notation HH := (@hausdorff_measure R X d).
Local Notation hHH := (@hausdorff_measure_is_measure R X d).
Local Notation hyp := (@subgraph_current_hypotheses R h2 n).
Local Notation good g := [set x : X |
  (subgraph_current_lower g x \is a fin_num) /\
  (subgraph_current_upper g x \is a fin_num)].

(** Source for [subgraph_core_coarea_tail_finite_limits_of_gap]:
    the reduction in the first sentence of the proof of Federer
    4.5.9 (3), p. 494, to the actual compactly supported case. *)
Theorem subgraph_core_coarea_tail_finite_limits_of_gap :
  (forall (P : C) (g : X -> R), hyp P g -> forall hB : rep (bd P),
    forall A : set EZ, borel_set A -> A `<=` subgraph_current_jump g ->
    is_measure_integral (measure_restrict HH A)
      (partial_function_total (fun x =>
        (subgraph_current_upper g x - subgraph_current_lower g x)%E))
      (@CurrentOpenAmbientVariation.value R h2 n d setT hV (bd P) hB A)) ->
  forall (T : C) (f : X -> R), hyp T f ->
  measure_almost_everywhere HH (good f).
Proof.
move=> hGap T f hT.
pose K (k : nat) := @metric_closed_ball R EZ 0 (k.+1%:R).
pose A (k : nat) := K k `&` ~` (good f).
have hNull k : HH (A k) = 0%E.
  have hK := @euclidean_norm_closed_ball_compact R n 0 (k.+1%:R).
  have [chi [P [W [hChi [_ [hKW [hP' [hNormal hLimits]]]]]]]] :=
    @subgraph_core_coarea_tail_compact_localization R h2 n T f (K k) hT hK.
  pose g x := (chi x * f x)%R.
  pose L := @real_function_support R EZ chi.
  have hL : compact L := smooth_cutoff_compact hChi.
  have hOff x : ~ L x -> g x = 0.
    by move=> hx; rewrite /g
      (@real_function_zero_off_support R EZ chi x hx) mul0r.
  have hB : rep (bd P) := hNormal.1.2.
  have hAE := @subgraph_core_coarea_tail_compact_finite_limits R h2 hCovers d
    P g L hP' hNormal hB hL hOff (hGap P g hP' hB).
  apply: (measure_null_subset hHH _ hAE)=> x [hx hxBad] hGood.
  have [eL eU] := hLimits x (hKW x hx).
  apply: hxBad.
  by move: hGood; rewrite /g /= eL eU.
have hAll := @measure_null_countable_union R X [the choiceType of (nat : Type)]
  HH hHH setT A (countableP _) (fun k _ => hNull k).
apply: (measure_null_subset hHH _ hAll)=> x hx.
pose k := Num.bound (mdist (0 : EZ) x).
have hxK : K k x.
  apply: le_trans (ltW (archi_boundP (mdist_ge0 (0 : EZ) x))) _.
  by rewrite ler_nat leqnSn.
by exists k; last split.
Qed.

(** Source for [subgraph_core_coarea_tail_finite_limits_of_sections]:
    the proof of Federer 4.5.9 (3), p. 494, through the gap identity
    (15), obtained by Fubini from the earlier (14) and (16). *)
Theorem subgraph_core_coarea_tail_finite_limits_of_sections :
  (forall (P : C) (g : X -> R), hyp P g ->
    is_countably_measure_m_rectifiable HH d (subgraph_current_jump g)) ->
  (forall (P : C) (g : X -> R), hyp P g -> forall hB : rep (bd P),
    forall A : set EZ, borel_set A -> A `<=` subgraph_current_jump g ->
    let mA := @CurrentOpenAmbientVariation.value
      R h2 n d setT hV (bd P) hB A in
    (mA < +oo)%E ->
    is_measure_integral (@lebesgue_scalar_measure R) (partial_function_total
      (fun s : R => HH (A `&` [set x : X |
        (subgraph_current_lower g x <= s%:E)%E /\
        (s%:E <= subgraph_current_upper g x)%E]))) mA) ->
  forall (T : C) (f : X -> R), hyp T f ->
  measure_almost_everywhere HH (good f).
Proof.
move=> h16 h14.
apply: subgraph_core_coarea_tail_finite_limits_of_gap.
move=> P g hP' hB.
apply: (@subgraph_core_gap_variation_of_finite_sections R h2 d P g hB).
- exact: (@h16 P g hP').
exact: (@h14 P g hP' hB).
Qed.

End SubgraphCoreCoareaTailExhaustion.
