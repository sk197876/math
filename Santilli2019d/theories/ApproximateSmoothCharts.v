(** Santilli (2019), Remark 2.10 and the proof of 2.11, pp. 1021–1022.
    The value agreement sets of the smooth functions are measurable.
    Measurability of a field follows from its almost everywhere
    agreement with measurable fields on a countable cover. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology cardinality.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanMetricSeparability RealMetricBackground
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages PartialFunctionPair PartialFunctionPostcomposition
  MeasureUP MeasureBasic MeasureRestriction MeasureFiniteClosure MeasureCountableClosure MeasureAlmostUP MeasureAlmostBasic
  TopologicalBorel MeasurableFunctionUP MeasurableFunctionBorel MeasurableMetricDistance MeasurableAlmostModification.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateSmoothCharts.
Variables (R : realType) (m l : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R l)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation measurable mu f := (is_measure_measurable_function mu (partial_function_total f)).

Lemma santilli_restricted_measurable_intersection (A S : set X) :
  measure_measurable L A -> measure_measurable (measure_restrict L A) S ->
  measure_measurable L (A `&` S).
Proof.
move=> A_meas S_meas U.
rewrite (A_meas U) [U `&` A]setIC.
have split_S := S_meas U.
rewrite /measure_restrict in split_S.
have inside : A `&` (U `&` S) = U `&` (A `&` S).
  by apply/seteqP; split=> x [first [second Sx]]; repeat split.
have outside : A `&` (U `\` S) = (U `\` (A `&` S)) `&` A.
  apply/seteqP; split=> x.
  - move=> [Ax [Ux no_S]]; split; last exact: Ax.
    by split=> // -[_ Sx].
  - move=> [[Ux no_AS] Ax]; split; first exact: Ax.
    by split=> // Sx; apply: no_AS; split.
rewrite inside outside in split_S.
rewrite split_S (A_meas (U `\` (A `&` S))).
have equal : (U `\` (A `&` S)) `\` A = U `\` A.
  apply/seteqP; split=> x; first by move=> [[Ux _] no_A]; split.
  by move=> [Ux no_A]; split=> //; split=> // -[Ax _].
by rewrite equal addeA.
Qed.

Lemma santilli_2_10_agreement_set_measurable (A : set X) (f g : X -> Y) :
  measure_measurable L A -> measurable (measure_restrict L A) f -> measurable L g ->
  measure_measurable L (A `&` [set x | f x = g x]).
Proof.
move=> A_meas f_meas g_meas.
apply: santilli_restricted_measurable_intersection A_meas _.
pose nu := measure_restrict L A.
have nu_measure := measure_restrict_is_measure LM A.
have g_restrict : measurable nu g.
  constructor.
  - rewrite partial_function_total_domain; exact: measure_almost_everywhere_true nu_measure.
  - move=> W open_W.
    exact: (@measure_restrict_measurable R X L A _
      (@measurable_function_open_preimage R X Y L _ g_meas W open_W)).
have [D [D_count D_dense]] := euclidean_metric_separable R l.
have d_meas := @measurable_partial_metric_distance R X Y nu nu_measure D
  (partial_function_total f) (partial_function_total g) D_count D_dense f_meas g_restrict.
have zero_preimage : partial_function_preimage
    (partial_metric_distance (partial_function_total f) (partial_function_total g))
    [set (0 : real_line_metric R)] = [set x : X | f x = g x].
  rewrite /partial_metric_distance partial_function_postcompose_preimage.
  apply/seteqP; split=> x.
  - move=> [[u v] [[fu gv] d0]]; change (f x = u) in fu; change (g x = v) in gv.
    change (f x = g x); rewrite fu gv.
    exact: (@inner_distance_separates R (R_n R l) _ (@euclidean_inner_productP R l) u v d0).
  - move=> equal; exists (f x,g x); split; first by split.
    by change (mdist (f x) (g x) = 0); rewrite equal mdistxx.
rewrite -zero_preimage.
apply: (@measurable_function_borel_preimage R X (real_line_metric R) nu nu_measure _ d_meas).
have singleton_compact := @compact_set1 (real_line_metric R) 0.
have singleton_closed := compact_closed (@metric_hausdorff R (real_line_metric R)) singleton_compact.
exact: closed_borel_set singleton_closed.
Qed.

Lemma santilli_2_10_measurable_from_countable_agreement (A : set X) (h : X -> Y)
    (C : nat -> set X) (g : nat -> X -> Y) :
  (forall j, measure_measurable L (C j)) -> (forall j, C j `<=` A) ->
  (forall j, measurable L (g j)) -> L (A `\` (\bigcup_j C j)) = 0%E ->
  (forall j, measure_almost_everywhere_on L (C j) [set x | h x = g j x]) ->
  measurable (measure_restrict L A) h.
Proof.
move=> C_meas C_A g_meas covers agrees.
pose N := (A `\` (\bigcup_j C j)) `|` (\bigcup_j (C j `\` [set x | h x = g j x])).
have N_null : L N = 0%E.
  apply: (measure_null_union LM covers).
  exact: (@measure_null_countable_union R X nat L LM setT _ (countableP _) (fun j _ => agrees j)).
pose nu := measure_restrict L A.
have nu_measure := measure_restrict_is_measure LM A.
have nu_null : nu N = 0%E :=
  @measure_null_subset R X L LM (A `&` N) N (fun x hx => hx.2) N_null.
constructor.
- rewrite partial_function_total_domain; exact: measure_almost_everywhere_true nu_measure.
move=> W open_W; rewrite partial_function_total_preimage.
pose S := \bigcup_j (C j `&` (g j @^-1` W)).
have S_meas : measure_measurable L S.
  apply: (@measure_measurable_countable_union R X nat L LM setT _ (countableP _))=> j _.
  apply: (measure_measurable_intersection LM (C_meas j)).
  by move: (measurable_function_open_preimage (g_meas j) open_W); rewrite partial_function_total_preimage.
apply: (@measurable_set_null_modification R X nu nu_measure S _ (N `|` (~` A)) _ _).
- apply: (@measure_null_union R X nu nu_measure N (~` A) nu_null).
  by rewrite /nu /measure_restrict setICr (measure_empty LM).
- move=> x outside; have Ax : A x by apply: contrapT=> outside_A; apply: outside; right.
  have on_cover : (\bigcup_j C j) x by apply: contrapT=> missed; apply: outside; left; left; split.
  have equal j : C j x -> h x = g j x.
    move=> Cx; apply: contrapT=> different; apply: outside; left; right; exists j=> //; split.
  split.
  + by move=> [j _ [Cx Wx]]; rewrite /preimage /= (equal j Cx).
  + by move=> Wx; have [j _ Cx] := on_cover; exists j=> //; split=> //; rewrite /preimage /= -(equal j Cx).
exact: measure_restrict_measurable S_meas.
Qed.

End ApproximateSmoothCharts.
