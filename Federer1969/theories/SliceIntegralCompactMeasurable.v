(** Federer (1969), 4.3.9(3), p. 445, with 4.3.11, p. 448.
    The compact integral normal-mass sublevels of 4.2.17(2),
    p. 414, transfer the slice measurability of 4.3.2(5),
    pp. 438–439, from the ordinary to the integral flat metric. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureCountableClosure
  MeasurableAlmostModification MeasurableFunctionUP MeasurableFunctionBorel
  MeasurablePairs MeasurablePostcomposition MeasurableGraphEquivalence MeasurableTotalBasic
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages PartialFunctionPair
  PartialFunctionPostcomposition TopologicalBorel BorelFunctionUP BorelFunctionBasic
  MetricSubsetBackground MetricSubsetCorestriction MetricSubsetPairInclusion
  CompactMetricSubset CompactCoverSeparability SeparableMetricBaseConstruction CountableOpenBaseUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope classical_set_scope.

(** Source for [slice_compact_cover_lift_measurable]: use the compact
    images of the countably many sublevels and their closed subsets.
    The Borel operations are those of 2.2.1, pp. 59–60. The conull
    agreement uses 2.3.2, p. 73, and 2.1.3(6), p. 55. *)
Lemma slice_compact_cover_lift_measurable (R : realType) (Y : choiceType)
    (G H : metricType R) (mu : set Y -> \bar R) (hm : is_measure mu)
    (e : G -> H) (he : continuous e) (hInject : injective e)
    (I : countType) (K : I -> set G) (hK : forall j, compact (K j))
    (u : Y -> G) (v : Y -> H) :
  is_measure_measurable_function mu (partial_function_total v) ->
  measure_almost_everywhere mu [set y | e (u y) = v y /\ exists j, K j (u y)] ->
  is_measure_measurable_function mu (partial_function_total u).
Proof.
move=> hv hAE; constructor.
- rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hm.
move=> O hO; rewrite partial_function_total_preimage.
pose A j := e @` (K j `&` O).
have hImageBorel j : borel_set (A j).
  have hEq : A j = (e @` K j) `\` (e @` (K j `&` (~` O))).
    apply/seteqP; split=> [z [x [hx ho] <-]|z [[x hx <-] hEx]].
    + split; first by exists x.
      by move=> [w [_ hw] hwx]; apply: hw; rewrite (hInject _ _ hwx).
    exists x; last reflexivity.
    split=> //; apply: contrapT=> hNot; apply: hEx; by exists x.
  rewrite hEq; apply: borel_set_difference; apply: closed_borel_set;
    apply: (compact_closed (@metric_hausdorff R H)).
  - exact: continuous_compact (continuous_subspaceT he) (hK j).
  exact: continuous_compact (continuous_subspaceT he) (compact_closedI (hK j) (open_closedC hO)).
pose U := \bigcup_(j in [set: I]) (v @^-1` A j).
have hUm : measure_measurable mu U.
  apply: (measure_measurable_countable_union hm (countableP _))=> j _.
  have h := measurable_function_borel_preimage hm hv (hImageBorel j).
  by rewrite partial_function_total_preimage in h.
apply: (@measurable_set_null_modification R Y mu hm U _ _ hAE _ hUm)=> y hy.
have [hEq [j hj]] : e (u y) = v y /\ exists j, K j (u y) by apply: contrapT=> h; exact: hy h.
split.
- move=> [l _ [x [hx hO'] hX]].
  have hE : x = u y by apply: hInject; rewrite hX hEq.
  by rewrite hE in hO'.
move=> hyO; exists j=> //; by exists (u y).
Qed.

(** Source for [slice_compact_corestriction]: the countable compact
    covering for the normal-mass sublevels of 4.2.17(2), p. 414,
    makes their inherited metric topology separable as in 3.4.5,
    p. 319. Include a point for the total representative. *)
Lemma slice_compact_corestriction (R : realType) (Y : choiceType) (G : metricType R)
    (mu : set Y -> \bar R) (hm : is_measure mu) (a : G) (I : countType)
    (C : I -> set G) (hC : forall i, compact (C i)) (u : Y -> G) :
  is_measure_measurable_function mu (partial_function_total u) ->
  measure_almost_everywhere mu [set y | exists i, C i (u y)] ->
  exists A : set G, exists D : set (metric_subset A), exists v : Y -> metric_subset A,
    countable D /\ dense D /\ is_measure_measurable_function mu (partial_function_total v) /\
    measure_almost_everywhere mu [set y | (val (v y) : G) = u y].
Proof.
move=> hu hAE.
pose C0 (i : option I) := if i is Some j then C j else [set a].
pose A := \bigcup_(i in [set: option I]) C0 i.
pose G0 := [the metricType R of metric_subset A].
have hSub i : C0 i `<=` A by move=> x hx; exists i.
have hC0 i : compact (C0 i) by case: i=> [j|]; [exact: hC|exact: compact_set1].
have ha : A a := @hSub None a erefl.
pose a0 : G0 := Sub a (mem_set ha).
pose K (i : option I) := [set x : G0 | C0 i (val x)].
have hK i : compact (K i).
  pose j := @metric_subset_corestriction R G (metric_subset (C0 i)) A
    (fun z : metric_subset (C0 i) => (val z : G)) (fun z => @hSub i (val z) (set_valP z)).
  have hj : continuous j := @metric_subset_corestriction_continuous R G _ A _ _
    (@metric_subset_inclusion_continuous R G (C0 i)).
  have he : K i = j @` setT.
    apply/seteqP; split=> [x hx|_ [x _ <-]]; last exact: set_valP x.
    exists (Sub (val x) (mem_set hx))=> //; apply: val_inj; by [].
  rewrite he; exact: continuous_compact (continuous_subspaceT hj) (@compact_metric_subset_whole R G (C0 i) (hC0 i)).
have hCover (x : G0) : exists i, K i x.
  have [i _ hi] := set_valP x; by exists i.
have [D [hCount hDense]] := @countable_compact_cover_separable R G0 a0 [the countType of (option I)] K hK hCover.
pose v (y : Y) : G0 := insubd a0 (u y).
have hEq : measure_almost_everywhere mu [set y | (val (v y) : G) = u y].
  apply: (measure_almost_everywhere_mono hm _ hAE)=> y [i hi].
  have hAy : A (u y) := @hSub (Some i) _ hi.
  change ((val (v y) : G) = u y).
  by rewrite /v val_insubd (mem_set hAy).
exists A,D,v; split=> //; split=> //; split=> //.
apply: (@slice_compact_cover_lift_measurable R Y G0 G mu hm (fun x : G0 => (val x : G))
  (@metric_subset_inclusion_continuous R G A) val_inj [the countType of (option I)] K hK v u hu).
by apply: (measure_almost_everywhere_mono hm _ hEq)=> y hy; split; [exact: hy|exact: hCover].
Qed.

(** Source for [slice_compact_fields_pair]: the countable product
    argument in 2.3.2(5), p. 73, applies in the separable ranges of
    the compact covers. The open inverse images transfer across the
    conull equalities of 2.3.2, p. 73. *)
Lemma slice_compact_fields_pair (R : realType) (Y : choiceType) (G H : metricType R)
    (mu : set Y -> \bar R) (hm : is_measure mu) (a : G) (b : H)
    (I J : countType) (C : I -> set G) (D : J -> set H)
    (hC : forall i, compact (C i)) (hD : forall j, compact (D j))
    (u : Y -> G) (v : Y -> H) :
  is_measure_measurable_function mu (partial_function_total u) ->
  is_measure_measurable_function mu (partial_function_total v) ->
  measure_almost_everywhere mu [set y | exists i, C i (u y)] ->
  measure_almost_everywhere mu [set y | exists j, D j (v y)] ->
  is_measure_measurable_function mu (partial_function_total (fun y => (u y,v y))).
Proof.
move=> hu hv hU hV.
have [A [E [u0 [hE [hEd [hu0 eU]]]]]] := @slice_compact_corestriction R Y G mu hm a I C hC u hu hU.
have [B [F [v0 [hF [hFd [hv0 eV]]]]]] := @slice_compact_corestriction R Y H mu hm b J D hD v hv hV.
have [UA hUA] := separable_metric_countable_base_exists hE hEd.
have [VB hVB] := separable_metric_countable_base_exists hF hFd.
have hPair := @measurable_partial_function_pair R Y [the topologicalType of metric_subset A]
  [the topologicalType of metric_subset B] nat nat
  mu hm (partial_function_total u0) (partial_function_total v0) UA VB
  (countable_base_open hUA) (countable_base_refines hUA)
  (countable_base_open hVB) (countable_base_refines hVB) hu0 hv0.
pose inc (x : metric_subset A * metric_subset B) := ((val x.1 : G),(val x.2 : H)).
have hInc : is_borel_function inc.
  apply: continuous_borel_function.
  exact: (@metric_subset_pair_inclusion_continuous R G H A B).
have hPost := @measurable_function_borel_postcomposition R Y _ _ mu hm _ inc hPair hInc.
constructor.
- rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hm.
move=> O hO; rewrite partial_function_total_preimage.
have hO' := @measurable_function_open_preimage R Y [the topologicalType of (G*H)%type] mu _ hPost O hO.
have hConull := measure_almost_everywhere_and hm eU eV.
apply: (@measurable_set_null_modification R Y mu hm _ _ _ hConull _ hO')=> y hy.
have [heU heV] : (val (u0 y) : G) = u y /\ (val (v0 y) : H) = v y.
  by apply: contrapT=> h; exact: hy h.
split.
- move=> [z [[[x w] [[eX eW] <-]] hz]].
  change (u0 y = x) in eX; change (v0 y = w) in eW.
  by rewrite -eX -eW /inc /= heU heV in hz.
move=> hyO; exists (u y,v y); split=> //.
exists (u0 y,v0 y); split; first by split.
by rewrite /inc /= heU heV.
Qed.

(** Source for [slice_compact_fields_continuous]: use the measurable
    pair of Federer 2.3.2(5), p. 73, and continuous composition in
    2.3.2(4), p. 73. The image of each pair of compact sets supplies
    the next compact cover. *)
Lemma slice_compact_fields_continuous (R : realType) (Y : choiceType) (G H : metricType R)
    (Z : topologicalType) (mu : set Y -> \bar R) (hm : is_measure mu) (a : G) (b : H)
    (I J : countType) (C : I -> set G) (D : J -> set H)
    (hC : forall i, compact (C i)) (hD : forall j, compact (D j))
    (u : Y -> G) (v : Y -> H) (F : G * H -> Z) (hF : continuous F) :
  is_measure_measurable_function mu (partial_function_total u) ->
  is_measure_measurable_function mu (partial_function_total v) ->
  measure_almost_everywhere mu [set y | exists i, C i (u y)] ->
  measure_almost_everywhere mu [set y | exists j, D j (v y)] ->
  is_measure_measurable_function mu (partial_function_total (fun y => F (u y,v y))) /\
  (forall i j, compact (F @` (C i `*` D j))) /\
  measure_almost_everywhere mu [set y | exists ij : I*J, (F @` (C ij.1 `*` D ij.2)) (F (u y,v y))].
Proof.
move=> hu hv hU hV; split.
- have hPair := @slice_compact_fields_pair R Y G H mu hm a b I J C D hC hD u v hu hv hU hV.
  exact: (@measurable_total_borel_postcomposition R Y [the topologicalType of (G*H)%type] Z
    mu hm (fun y => (u y,v y)) F hPair (continuous_borel_function hF)).
split.
- move=> i j; exact: continuous_compact (continuous_subspaceT hF) (compact_setX (hC i) (hD j)).
apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_and hm hU hV)).
move=> y [[i hi] [j hj]]; exists (i,j); by exists (u y,v y).
Qed.
