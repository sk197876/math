(** Federer (1969), 4.5.9(16),(17), p. 490. The countable set of
    good levels covers the jump set by rectifiable exterior-normal
    sets up to a Hausdorff null exceptional set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanBlockLinearMaps NormalTopSlab
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureAlmostBasic HausdorffMeasure MetricDensities RectifiableSetUP
  CountablyMeasureRectifiableOperations LebesgueScalarMeasure
  MeasurableFunctionUP SummableRealFunctionUP ExtendedRealOrderTopology
  SubgraphCurrentHead SubgraphCoreDenseGoodLevels SubgraphCoreJumpLevelDensity
  GaussGreenExteriorNormal SubgraphCoreNormalJump.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreJumpCover.
Variable R : realType.
Variable j : nat.
Local Notation n := j.+1.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n+1))).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation H := (@hausdorff_measure R [the metricType R of Z] j).
Local Notation hH := (@hausdorff_measure_is_measure R [the metricType R of Z]
  j).
Local Notation p := (@normal_top_projection R n).
Local Notation h := (@normal_top_height R n).
Local Notation i := (@euclidean_first_injection R n 1).
Variable f : R_n R n -> R.
Hypothesis hF : is_measure_measurable_function L (real_total_integrand f).
Local Notation lo := (subgraph_current_lower f).
Local Notation hi := (subgraph_current_upper f).
Local Notation E := (subgraph_current_jump f).
Local Notation G := (subgraph_current_region f).
Local Notation Q s := ([set x : Z | s <= f x]).
Local Notation M s := [set x : Z |
  (0 < upper_metric_density n (measure_restrict L (Q s)) x)%E /\
  (0 < upper_metric_density n (measure_restrict L (~` Q s)) x)%E].
Local Notation N s := [set x : Z | exists u : Z,
  @is_gauss_green_exterior_normal R n (Q s) x u].
Local Notation J s := [set x : Z | (lo x < s%:E < hi x)%E].

(** Source for [subgraph_core_jump_cover_of_good_levels]: the final
    countable union and null-exception argument on p. 490. The two
    per-level properties are exactly the consequences of 4.5.6
    for the almost-everywhere normal positive level boundaries. *)
Theorem subgraph_core_jump_cover_of_good_levels (A : set R) :
  measure_almost_everywhere (@lebesgue_scalar_measure R) A ->
  (forall s : R, A s ->
    is_countably_measure_m_rectifiable H j (N s) /\ H (M s `\` N s) = 0%E) ->
  is_countably_measure_m_rectifiable H j E /\
  measure_almost_everywhere_on H E [set b : Z | exists u : Z,
    inner_norm (@euclidean_inner_productP R n) u = 1 /\
    (forall s : R, (lo b < s%:E < hi b)%E ->
      @is_gauss_green_exterior_normal R n (Q s) b u) /\
    (forall a : X, p a = b -> (lo b < (h a)%:E < hi b)%E ->
      @is_gauss_green_exterior_normal R (n+1) G a (i u))].
Proof.
move=> hA hLevels.
have [B [hCount hBA hDense]] := subgraph_core_dense_good_levels hA.
have hRect s (hs : B s) : is_countably_measure_m_rectifiable H j (N s).
  exact: (hLevels s (hBA s hs)).1.
have hNull s (hs : B s) : H (J s `\` N s) = 0%E.
  apply: (measure_null_subset hH _ (hLevels s (hBA s hs)).2).
  move=> x [hx hn]; split; last exact hn.
  exact: subgraph_core_between_levels_mixed hx.
pose bad := \bigcup_(s in B) (J s `\` N s).
have hBad : H bad = 0%E := measure_null_countable_union hH hCount hNull.
have hCovered : E `<=` (\bigcup_(s in B) N s) `|` bad.
  move=> x hx.
  have [q [hq hqb]] := @extended_rationals_order_dense R _ _ hx.
  have [r [hr hru]] := @extended_rationals_order_dense R _ _ hqb.
  have hOrder : (ratr q : R) < ratr r by move: hr; rewrite lte_fin.
  have [s [hs /andP [hsq hsr]]] := @hDense _ _ hOrder.
  have hJ : J s x.
    apply/andP; split.
    - apply: lt_trans hq _; by rewrite lte_fin.
    apply: lt_trans _ hru; by rewrite lte_fin.
  case: (pselect (N s x)) => hh; [left|right]; exists s=> //; by split.
have hRectUnion := @countably_measure_rectifiable_countable_union R
  [the metricType R of Z] [the choiceType of (R : Type)] H j B
  (fun s => N s) hH hCount hRect.
have hAll : is_countably_measure_m_rectifiable H j ((\bigcup_(s in B) N s) `|`
  bad).
  case: hRectUnion=> _ [C [hC hNC]].
  split; first exact hH.
  exists C.
  split; first exact hC.
  apply: (measure_null_subset hH _ (measure_null_union hH hNC hBad)).
  by move=> x [[hx|hx] hNot]; [left; split|right].
split; first exact: countably_measure_rectifiable_subset hCovered hAll.
apply: (@measure_almost_everywhere_on_implication R Z H _ _).2.
have hConull : measure_almost_everywhere H (~` bad).
  by rewrite /measure_almost_everywhere setCK.
apply: (measure_almost_everywhere_mono hH _ hConull).
move=> b hGood hb.
apply: (@subgraph_core_normal_jump_from_good_levels R n f hF B hDense b hb).
move=> s hs hJ.
apply: contrapT => hn; apply: hGood.
by exists s; [exact hs|split].
Qed.
End SubgraphCoreJumpCover.
