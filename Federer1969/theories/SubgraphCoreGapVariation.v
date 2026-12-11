(** Federer (1969), 4.5.9 (15), p. 493. Use (16) to make the actual
    Hausdorff measure restricted to a Borel part of the jump set
    countably measurable. The Borel indicator case of (14) then
    identifies its vertical gap integral with boundary variation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed NormalTopCoefficient
  RectifiableSetUP RectifiableFiniteHausdorffMass
  CountablyRectifiableBorelEnlargement
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP
  TopologicalBorel
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  CountablyMeasurableUP CountablyMeasurableUnions CountablyMeasurableSubsets
  MeasureIntegralUP PartialFunctionBasic LebesgueScalarMeasure
  SubgraphCurrentHead SubgraphCurrentBorel SubgraphCoreGapFubini
  SubgraphCoreGapSectionsExhaustion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreGapRestriction.
Variable R : realType.
Variables n m : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation HH := (@hausdorff_measure R X m).

(** Source for [subgraph_core_gap_rectifiable_restriction_countable]:
    the countable finite-measure cover required for the Fubini step
    in Federer 4.5.9 (15), p. 493, using (16). The covering sets
    can be closed and the omitted part remains null. *)
Lemma subgraph_core_gap_rectifiable_restriction_countable (E W : set X) :
  is_countably_measure_m_rectifiable HH m E -> W `<=` E ->
  measure_countably_measurable (measure_restrict HH W) setT.
Proof.
move=> [hH [F [hF hFE]]] hWE.
pose alpha := measure_restrict HH W.
have hAlpha := measure_restrict_is_measure hH W.
have [G [hG [hGr hFG]]] := countably_rectifiable_closed_family_enlargement hF.
pose U := \bigcup_(A in G) A.
have hNull : alpha (~` U) = 0%E.
  change (HH (W `&` ~` U) = 0%E).
  apply: (measure_null_subset hH _ hFE)=> x [hxW hxU]; split.
  - exact: hWE x hxW.
  by move=> hxF; apply: hxU; exact: hFG x hxF.
have hUC : measure_countably_measurable alpha U.
  exists G; split=> //; split=> // A hA.
  have [hCl hRect] := hGr A hA.
  split.
  - apply: measure_restrict_measurable.
    exact: (@borel_regular_borel_measurable R X HH hH
      (@hausdorff_measure_borel_regular R X m) A (closed_borel_set hCl)).
  apply: le_lt_trans _ (rectifiable_finite_hausdorff_mass hRect).
  by apply: (measure_mono hH)=> x [_ hx].
have hNC := null_set_countably_measurable hAlpha hNull.
have e : U `|` ~` U = setT.
  apply/seteqP; split=> x _; first exact: I.
  by case: (pselect (U x))=> hx; [left|right].
by rewrite -e; exact: countably_measurable_binary_union hUC hNC.
Qed.

End SubgraphCoreGapRestriction.

Section SubgraphCoreGapVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hP).
Local Notation EZ := (real_norm_metric_space (inner_norm_real_norm hP)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation rep := (@is_integration_representable_current R h2 n d setT hV).
Local Notation H := (@hausdorff_measure R X d).
Local Notation hH := (@hausdorff_measure_is_measure R X d).

Variables (T : C) (f : X -> R).
Hypothesis hB : rep (bd T).
Local Notation var :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV (bd T) hB).
Local Notation jump := (subgraph_current_jump f).
Local Notation lam := (subgraph_current_lower f).
Local Notation upper := (subgraph_current_upper f).

(** Source for [subgraph_core_gap_variation_of_sections]: the exact
    extended gap variation of Federer 4.5.9 (15), pp. 483 and 493,
    derived from the Borel-indicator section formula of (14) and
    the countable rectifiability of the jump set in (16). *)
Theorem subgraph_core_gap_variation_of_sections (W : set EZ) :
  is_countably_measure_m_rectifiable H d jump -> W `<=` jump ->
  is_measure_integral (@lebesgue_scalar_measure R) (partial_function_total
    (fun s : R => H (W `&` [set x : X |
      (lam x <= s%:E)%E /\ (s%:E <= upper x)%E]))) (var W) ->
  is_measure_integral (measure_restrict H W)
    (partial_function_total (fun x : X => (upper x - lam x)%E)) (var W).
Proof.
move=> h16 hWE h14.
pose alpha := measure_restrict H W.
have hAlpha := measure_restrict_is_measure hH W.
apply: (@subgraph_core_gap_fubini R X alpha hAlpha lam upper (var W)
  _ _ _ _ h14).
- exact: (@subgraph_core_gap_rectifiable_restriction_countable
    R n d jump W h16 hWE).
- move=> c; apply: measure_restrict_measurable.
  exact: (@borel_regular_borel_measurable R X H hH
    (@hausdorff_measure_borel_regular R X d) _
    (@subgraph_current_lower_superlevel_borel R n f c)).
- move=> c; apply: measure_restrict_measurable.
  exact: (@borel_regular_borel_measurable R X H hH
    (@hausdorff_measure_borel_regular R X d) _
    (@subgraph_current_upper_sublevel_borel R n f c)).
rewrite /measure_almost_everywhere /alpha /measure_restrict.
apply: (measure_null_subset hH _ (measure_empty hH))=> x [hx hn].
exact: hn (hWE x hx).
Qed.

(** Source for [subgraph_core_gap_variation_of_finite_sections]:
    the identity of Federer 4.5.9 (15), p. 483, derived from (14)
    on finite-variation Borel indicators and the assertion (16). *)
Theorem subgraph_core_gap_variation_of_finite_sections :
  is_countably_measure_m_rectifiable H d jump ->
  (forall A : set EZ, borel_set A -> A `<=` jump -> (var A < +oo)%E ->
    is_measure_integral (@lebesgue_scalar_measure R) (partial_function_total
      (fun s : R => H (A `&` [set x : X |
        (lam x <= s%:E)%E /\ (s%:E <= upper x)%E]))) (var A)) ->
  forall W : set EZ, borel_set W -> W `<=` jump ->
  is_measure_integral (measure_restrict H W)
    (partial_function_total (fun x : X => (upper x - lam x)%E)) (var W).
Proof.
move=> h16 h14 W hWB hWE.
apply: (@subgraph_core_gap_variation_of_sections W h16 hWE).
apply: (@subgraph_core_gap_sections_exhaustion R h2 d T f hB W hWB).
move=> A hAB hAW hAF.
exact: (@h14 A hAB (subset_trans hAW hWE) hAF).
Qed.

End SubgraphCoreGapVariation.
