(** Menne (2010), Theorem 2.5(1), pp. 375–376. Extend the
    multivalued graph to the closure of its domain, enumerate
    its Borel sheets there, and restrict to the original domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MetricClosedBalls MetricProductBackground
  CompleteMetricUP EuclideanInnerProduct InnerMetric EuclideanMetricCompleteness
  EuclideanMetricSeparability EuclideanClosedBallCompact TopologicalProductMaps
  ContinuousBorelPreimages TopologicalBorel BorelFamilyBasic PartialFunctionUP
  PartialMetricLipschitz MeasureUP MeasureFiniteClosure
  GrassmannAbbreviations EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  CountingMeasure.
From Menne2010 Require Import MultiplePoints MatchingMetric MatchingCompleteness
  LipschitzGraphCompletion SheetEnumeration.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeasurableSheetRestriction.
Variables (R : realType) (X V : metricType R) (Q : nat).
Local Notation M := [the metricType R of menne_multiple_point_space V Q].
Local Notation P := [the metricType R of metric_product X V].
Local Notation I := (nat * nat * nat)%type.
Variables (D : set X) (f : X -> M) (L : R).
Variable mu : set X -> \bar R.

Theorem menne_measurable_domain_lipschitz_sheets (o : V) :
  is_complete_metric_space X -> is_complete_metric_space V ->
  (forall v r, compact (@metric_closed_ball R V v r)) ->
  (exists DX : set X, countable DX /\ dense DX) ->
  (exists DV : set V, countable DV /\ dense DV) ->
  is_measure mu -> (forall B, borel_set B -> measure_measurable mu B) ->
  measure_measurable mu D -> 0 <= L ->
  (forall x y, D x -> D y ->
    menne_matching_distance (f x) (f y) <= L * mdist x y) ->
  exists h : I -> partial_function X V,
    (forall i, is_partial_metric_lipschitz_bound (h i) L /\
      measure_measurable mu (partial_function_domain (h i)) /\
      (borel_set D -> borel_set (partial_function_domain (h i)) /\
        borel_set [set z : P | partial_function_graph (h i) z.1 z.2]) /\
      forall x y, partial_function_graph (h i) x y ->
        menne_qvalued_graph D f (x,y)) /\
    forall x y, D x ->
      @counting_measure R _ [set i | partial_function_graph (h i) x y] =
        (menne_multiplicity (f x) y)%:R%:E.
Proof.
move=> complete_X complete_V compact_V sep_X sep_V
  hmu measurable_borel measurable_D nonnegative_L bound_f.
have complete_M := @menne_multiple_point_space_complete R V Q o compact_V.
have [g [hExt [hLip _]]] :=
  @menne_closed_lipschitz_graph R X M D f L complete_M nonnegative_L bound_f.
have [h' [hSheets hCount]] :=
  @menne_closed_domain_sheet_enumeration R X V Q (closure D) g L
    complete_X complete_V sep_X sep_V (@closed_closure X D) nonnegative_L hLip.
have single i x y z :
    (D x /\ partial_function_graph (h' i) x y) ->
    (D x /\ partial_function_graph (h' i) x z) -> y = z.
  move=> [_ hy] [_ hz].
  exact: (@partial_function_single_valued X V (h' i) x y z hy hz).
pose h i := @Build_partial_function X V
  (fun x y => D x /\ partial_function_graph (h' i) x y) (single i).
exists h; split.
- move=> i; have [bound_i [graph'_borel [domain'_borel graph'_sub]]] := hSheets i.
  have domain_e : partial_function_domain (h i) =
      D `&` partial_function_domain (h' i).
    apply/seteqP; split=> x.
    + by move=> [y [hx hy]]; split=> //; exists y.
    + by move=> [hx [y hy]]; exists y; split.
  split.
  + have [_ lip_i] := bound_i; split; first exact: nonnegative_L.
    by move=> x y a b [_ ha] [_ hb]; exact: (@lip_i x y a b ha hb).
  split.
  + rewrite domain_e.
    exact: (@measure_measurable_intersection R X mu hmu D _
      measurable_D (measurable_borel _ domain'_borel)).
  split.
  + move=> borel_D; rewrite domain_e; split.
    * exact: (borel_family_binary_intersection (borel_sets_family X)
        borel_D domain'_borel).
    * have e : [set z : P | partial_function_graph (h i) z.1 z.2] =
        (fst @^-1` D) `&` [set z : P | partial_function_graph (h' i) z.1 z.2]
        by [].
      rewrite e.
      apply: (borel_family_binary_intersection (borel_sets_family P))=> //.
      exact: (@continuous_borel_preimage P X (@fst X V)
        (@first_projection_continuous X V) D borel_D).
  + move=> x y [hx hy].
    have [_ support_y] := graph'_sub x y hy.
    by split=> //; rewrite -(hExt x hx).
- move=> x y hx.
  have e : [set i | partial_function_graph (h i) x y] =
      [set i | partial_function_graph (h' i) x y].
    apply/seteqP; split=> i; first by move=> [].
    by move=> hi; split.
  by rewrite e (hCount x y (subset_closure hx)) (hExt x hx).
Qed.

End MeasurableSheetRestriction.

Section EuclideanLipschitzSheets.
Variables (R : realType) (n m Q : nat).
Local Notation X := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R n)].
Local Notation V := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R m)].
Local Notation M := [the metricType R of menne_multiple_point_space V Q].
Local Notation P := [the metricType R of metric_product X V].
Local Notation I := (nat * nat * nat)%type.
Local Notation Leb := (@euclidean_lebesgue_measure R n).

Theorem menne_2_5_1 (D : set X) (f : X -> M) (L : R) :
  measure_measurable Leb D -> 0 <= L ->
  (forall x y, D x -> D y ->
    menne_matching_distance (f x) (f y) <= L * mdist x y) ->
  exists h : I -> partial_function X V,
    (forall i, is_partial_metric_lipschitz_bound (h i) L /\
      measure_measurable Leb (partial_function_domain (h i)) /\
      (borel_set D -> borel_set (partial_function_domain (h i)) /\
        borel_set [set z : P | partial_function_graph (h i) z.1 z.2]) /\
      forall x y, partial_function_graph (h i) x y ->
        menne_qvalued_graph D f (x,y)) /\
    forall x y, D x ->
      @counting_measure R _ [set i | partial_function_graph (h i) x y] =
        (menne_multiplicity (f x) y)%:R%:E.
Proof.
move=> measurable_D nonnegative_L bound_f.
refine (@menne_measurable_domain_lipschitz_sheets R X V Q D f L Leb
  (0 : R_n R m) (@euclidean_metric_complete R n) (@euclidean_metric_complete R m)
  (@euclidean_closed_metric_ball_compact R m)
  (@euclidean_metric_separable R n) (@euclidean_metric_separable R m)
  (euclidean_lebesgue_is_measure R n) (@euclidean_borel_measurable R n)
  measurable_D nonnegative_L bound_f).
Qed.

End EuclideanLipschitzSheets.
