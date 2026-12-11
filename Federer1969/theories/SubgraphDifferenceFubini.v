(** Federer (1969), 4.5.9, p. 488. The Lebesgue measure of the
    symmetric difference of two subgraphs over a Borel base is the
    integral of the absolute difference of their height functions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanBlockCoordinates EuclideanOneCoordinate
  EuclideanLebesgueDimensions EuclideanLebesgue EuclideanLebesgueBoxes
  EuclideanBlockSetIntegral TopologicalBorel ContinuousBorelPreimages
  MeasureUP MeasureBasic MeasureFiniteClosure MeasurePushforward
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureAlmostUP
  MeasureAlmostBasic MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic
  SummableRealFunctionUP NormalTopSlab SubgraphCurrentHead
  SubgraphCurrentRegionBorel SubgraphGraphMap SubgraphApproximateHeight
  SubgraphFibreDifference.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphDifferenceFubini.
Variable R : realType.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation LebX := (@euclidean_lebesgue_measure R (n + 1)).
Local Notation join := (@euclidean_block_join R n 1).
Local Notation p := (@normal_top_projection R n).
Local Notation G := (@subgraph_current_region R n).
Local Notation U := (@subgraph_current_upper R n).

Variables f k : Z -> R.
Variable B : set Z.
Local Notation A := (((G f `\` G k) `|` (G k `\` G f)) `&` (p @^-1` B)).

(** Source for [subgraph_difference_fibre_mass]: the fibre in the
    Fubini identity of Federer 4.5.9, p. 488, has length equal to the
    absolute height difference over the base set and is empty off it. *)
Local Lemma subgraph_difference_fibre_mass x :
  U f x = (f x)%:E -> U k x = (k x)%:E ->
  @euclidean_lebesgue_measure R 1 [set z | A (join (x, z))] =
    (if pselect (B x) then `|k x - f x| else 0)%:E.
Proof.
move=> hf hk.
case: pselect => hx; last first.
  have e : [set z | A (join (x, z))] = set0.
    apply/seteqP; split=> z; last by [].
    move=> [_ hB]; apply: hx.
    change (B (p (join (x, z)))) in hB.
    by rewrite subgraph_join_projection in hB.
  by rewrite e (measure_empty (euclidean_lebesgue_is_measure R 1)).
change (@positive_euclidean_lebesgue_measure R 0 [set z | A (join (x, z))]
  = (`|k x - f x|)%:E).
rewrite positive_euclidean_lebesgue_first /measure_pushforward.
pose embed := @euclidean_one_embed R.
have hMem (v : Z -> R) t : U v x = (v x)%:E ->
    G v (join (x, embed t)) <-> t <= v x.
  move=> hv.
  change (((@normal_top_height R n (join (x, embed t)))%:E <=
    U v (p (join (x, embed t))))%E <-> t <= v x).
  by rewrite subgraph_join_projection subgraph_join_height
    /embed /euclidean_one_embed ffunE hv lee_fin.
have hDiff t : A (join (x, embed t)) <->
    (t <= k x /\ ~ t <= f x) \/ (t <= f x /\ ~ t <= k x).
  pose y := join (x, embed t).
  change (((G f y /\ ~ G k y) \/ (G k y /\ ~ G f y)) /\ B (p y) <->
    (t <= k x /\ ~ t <= f x) \/ (t <= f x /\ ~ t <= k x)).
  rewrite /y subgraph_join_projection (hMem _ _ hf) (hMem _ _ hk).
  split; [by move=> [[hf'|hk'] _]; [right|left]|].
  by move=> [hk'|hf']; split=> //; [right|left].
have e : embed @^-1` [set z | A (join (x, z))] =
    [set t | (t <= k x /\ ~ t <= f x) \/ (t <= f x /\ ~ t <= k x)].
  apply/seteqP; split=> t; [exact: (hDiff t).1|exact: (hDiff t).2].
by rewrite e subgraph_fibre_difference_length.
Qed.

(** Source for [subgraph_difference_fubini]: the volume identity
    in the proof of Federer 4.5.9, p. 488. Use the actual Lebesgue block
    measure of 2.6.5 and Fubini (2.6.2), with the approximate heights
    identified on the conull domain supplied by 2.9.13. *)
Lemma subgraph_difference_fubini :
  borel_set B ->
  is_measure_measurable_function Leb (real_total_integrand f) ->
  is_measure_measurable_function Leb (real_total_integrand k) ->
  is_measure_integral Leb (real_total_integrand
    (fun x => if pselect (B x) then `|k x - f x| else 0)) (LebX A).
Proof.
move=> hB hf hk.
have hfa := subgraph_approximate_upper_almost_equal hf.
have hka := subgraph_approximate_upper_almost_equal hk.
have hPre := @euclidean_borel_measurable R (n + 1)
  (p @^-1` B) (continuous_borel_preimage
    (@subgraph_current_projection_continuous R n) hB).
have hGf := (subgraph_current_region_measurable f).1.
have hGk := (subgraph_current_region_measurable k).1.
have hmx := euclidean_lebesgue_is_measure R (n + 1).
have hm := euclidean_lebesgue_is_measure R n.
have hA : measure_measurable LebX A.
  apply: (@measure_measurable_intersection R X LebX hmx _ _ _ hPre).
  exact: (@measure_measurable_union R X LebX hmx _ _
    (@measure_measurable_difference R X LebX hmx _ _ hGf hGk)
    (@measure_measurable_difference R X LebX hmx _ _ hGk hGf)).
have hF := @euclidean_block_set_integral R n 1 A hA.
apply: (measure_integral_almost_equal hm hF).
apply: (measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_and hm hfa hka)) => x [hfx hkx].
exists (@euclidean_lebesgue_measure R 1 [set z | A (join (x, z))]); split.
  by [].
apply/real_total_integrand_graph; symmetry.
exact: subgraph_difference_fibre_mass hfx hkx.
Qed.

End SubgraphDifferenceFubini.
