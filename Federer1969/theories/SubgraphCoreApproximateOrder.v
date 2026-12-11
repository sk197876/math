(** Federer (1969), 4.5.9(5), pp. 491–492. The lower and upper
    approximate heights are ordered everywhere and agree almost
    everywhere. Their strict separation defines the Borel jump set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp cardinality
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric RealMetricBackground EuclideanLebesgueDimensions
  EuclideanLebesgueHaar EuclideanClosedBallVolume MetricClosedBalls
  EuclideanApproximateContext EuclideanApproximateRealOrder
  EuclideanZeroDensityUnion EuclideanZeroDensitySmallMass
  RealLineSeparability ExtendedRealOrderTopology CountableOrderIntervals
  TopologicalBorel BorelFunctionUP CenteredBallRelations
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  MeasurableApproximateContinuity SlicePropertiesFlatSummable
  SubgraphCurrentHead SubgraphCurrentBorel SubgraphCurrentMeanBorel
  SubgraphApproximateHeight SubgraphCoreDensityThreshold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreApproximateOrder.
Variable R : realType.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of Z]).
Variable f : R_n R n -> R.
Local Notation lo := (subgraph_current_lower f).
Local Notation hi := (subgraph_current_upper f).
Local Notation E := (subgraph_current_jump f).

(** Source for [subgraph_core_approximate_heights_ordered]: both
    endpoint graphs lie in C in the projection proof of (5). Two
    separated density-zero rays cannot cover a centred ball. *)
Lemma subgraph_core_approximate_heights_ordered (x : Z) : (lo x <= hi x)%E.
Proof.
rewrite leNgt; apply/negP=> hRev.
have [q [hq hql]] := @extended_rationals_order_dense R _ _ hRev.
have [s [hs hsl]] := @extended_rationals_order_dense R _ _ hql.
have hqs : (ratr q : R) < ratr s by move: hs; rewrite lte_fin.
have h0 := @subgraph_core_upper_threshold_density R n f x (ratr q) hq.
have h1 := @subgraph_core_lower_threshold_density R n f x (ratr s) hsl.
have h := euclidean_zero_density_union h0 h1.
have e : ([set z : Z | ratr q < f z] `|` [set z : Z | f z < ratr s]) = setT.
  apply/seteqP; split=> z; first by [].
  move=> _; case: (ltP (ratr q) (f z))=> hz; first by left.
  right; exact: le_lt_trans hz hqs.
rewrite e in h.
have [b [hb hSmall]] := euclidean_zero_density_small_mass h ltr01.
have hd : 0 < b/2 by rewrite divr_gt0 // ltr0n.
have hd' : b/2 < b by lra.
by move: (hSmall _ hd hd'); rewrite setTI mul1e ltxx.
Qed.

(** Source for [subgraph_core_jump_borel]: the strict gap E of
    Federer 4.5.9 is the countable union of rationally separated
    sublevel and superlevel sets. *)
Lemma subgraph_core_jump_borel : borel_set E.
Proof.
pose A (q : rat) := [set x : Z | (lo x < (ratr q : R)%:E)%E] `&`
  [set x : Z | ((ratr q : R)%:E < hi x)%E].
have -> : E = \bigcup_(q : rat) A q.
  apply/seteqP; split=> x.
  - move=> hx; have [q hq] := @extended_rationals_order_dense R _ _ hx.
    by exists q.
  by move=> [q _ [hq hqx]]; exact: lt_trans hq hqx.
apply: borel_set_countable_union; first exact: countableP.
move=> q _; apply: subgraph_current_borel_intersection.
- exact: (@subgraph_current_lower_borel R n f
    [set a : extended_real_line R | (a < (ratr q : R)%:E)%E]
    (@order_strict_lower_ray_open _
      [the orderTopologicalType _ of order_topology (\bar R)] (ratr q)%:E)).
exact: (@subgraph_current_upper_borel R n f
  [set a : extended_real_line R | ((ratr q : R)%:E < a)%E]
  (@order_strict_upper_ray_open _
    [the orderTopologicalType _ of order_topology (\bar R)] (ratr q)%:E)).
Qed.

(** Source for [subgraph_core_approximate_heights_almost_value]:
    Federer 4.5.9(5), p. 492, uses negligible Lebesgue measure of
    the jump set. Both approximate heights equal the real height
    by 2.9.13 and the order characterization of 3.1.3(4). *)
Lemma subgraph_core_approximate_heights_almost_value :
  is_measure_measurable_function Leb (real_total_integrand f) ->
  measure_almost_everywhere Leb [set x | lo x = (f x)%:E /\ hi x = (f x)%:E].
Proof.
move/subgraph_measurable_real_function => hf.
pose F := partial_function_total (f : Z -> real_line_metric R).
have hDom : measure_almost_everywhere Leb (partial_function_domain F).
  rewrite partial_function_total_domain; exact: measure_almost_everywhere_true
    hm.
have [D [hCount hDense]] := real_line_countable_dense R.
have hApprox := (@federer_2_9_13 R [the metricType R of Z]
  [the metricType R of real_line_metric R] Leb V D F
  (euclidean_approximate_context R n) hCount hDense hDom).1 hf.
apply: (@measure_almost_everywhere_mono R [the choiceType of Z]
  Leb hm _ _ _ hApprox) => x [a [ha hLim]].
have hfx : f x = a := ha.
rewrite -hfx in hLim.
have [hUpper hLower] := (euclidean_approximate_real_order_iff F x (f x)).1 hLim.
by split; rewrite /subgraph_current_lower /subgraph_current_upper
  /subgraph_current_function -slice_total_postcompose.
Qed.

(** Source for [subgraph_core_jump_lebesgue_null]: the vanishing
    Lebesgue measure of E in Federer 4.5.9(5), p. 492. *)
Lemma subgraph_core_jump_lebesgue_null :
  is_measure_measurable_function Leb (real_total_integrand f) -> Leb E = 0%E.
Proof.
move=> hF; have h := subgraph_core_approximate_heights_almost_value hF.
rewrite /measure_almost_everywhere in h.
apply: (measure_null_subset hm _ h)=> x hx [hl hu].
by move: hx; rewrite /subgraph_current_jump /= hl hu ltxx.
Qed.
End SubgraphCoreApproximateOrder.
