(** Federer (1969), 4.5.9 (3), p. 494. The gap identity of (15)
    rules out an infinite approximate-limit gap on the jump set.
    The two remaining same-sign cases are the high and low tails. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  InnerOwnNormTopology GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws NormalTopCoefficient
  HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralUniqueness MeasureFiniteUpperApproximant
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci
  CountableOrderIntervals ExtendedRealOrderTopology TopologicalBorel
  SubgraphCurrentHead SubgraphCurrentBorel SubgraphCurrentMeanBorel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreCoareaTailGap.
Variable R : realType.
Variable d : nat.
Local Notation n := d.+1.
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hP).
Local Notation EZ := (real_norm_metric_space (inner_norm_real_norm hP)).
Local Notation HH := (@hausdorff_measure R X d).
Local Notation hHH := (@hausdorff_measure_is_measure R X d).

Variable f : R_n R n -> R.
Local Notation lam := (subgraph_current_lower f).
Local Notation upper := (subgraph_current_upper f).
Local Notation jump := (subgraph_current_jump f).
Local Notation gap := (fun x : X => (upper x - lam x)%E).

(** Source for [subgraph_core_coarea_tail_jump_borel]: the set E
    in Federer 4.5.9 (15), p. 483, is Borel by the approximate-limit
    Borel laws in (2) and the countable rational comparison. *)
Lemma subgraph_core_coarea_tail_jump_borel : @borel_set EZ jump.
Proof.
apply: (inner_own_norm_borel_iff hP jump).1.
pose A q := [set x : X | (lam x < (ratr q : R)%:E)%E].
pose B q := [set x : X | ((ratr q : R)%:E < upper x)%E].
have e : jump = \bigcup_(q in [set: rat]) (A q `&` B q).
  apply/seteqP; split=> x.
  - move=> hx; have [q [hq h'q]] := extended_rationals_order_dense hx.
    by exists q; last split.
  by move=> [q _ [hq h'q]]; exact: lt_trans hq h'q.
rewrite e.
apply: borel_set_countable_union; first exact: countableP.
move=> q _; apply: subgraph_current_borel_intersection.
- change (borel_set ((subgraph_current_lower f : X -> extended_real_line R)
    @^-1` [set y | (y < (ratr q : R)%:E)%E])).
  apply: (@subgraph_current_lower_borel R n f).
  exact: (@order_strict_lower_ray_open _
    [the orderTopologicalType _ of order_topology (\bar R)] (ratr q)%:E).
change (borel_set ((subgraph_current_upper f : X -> extended_real_line R)
  @^-1` [set y | ((ratr q : R)%:E < y)%E])).
apply: (@subgraph_current_upper_borel R n f).
exact: (@order_strict_upper_ray_open _
  [the orderTopologicalType _ of order_topology (\bar R)] (ratr q)%:E).
Qed.

Hypothesis h2 : (1 + 1 : R) != 0%R.
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation rep := (@is_integration_representable_current R h2 n d setT hV).

Variable T : C.
Hypothesis hB : rep (bd T).
Local Notation mu :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV (bd T) hB).
Hypothesis hFin : (mu setT < +oo)%E.
Hypothesis h15 : forall A : set EZ, borel_set A -> A `<=` jump ->
  is_measure_integral (measure_restrict HH A) (partial_function_total gap)
    (mu A).

(** Source for [subgraph_core_coarea_tail_infinite_gap_null]: the
    use of (15) at the end of the proof of (3) in Federer 4.5.9,
    p. 494. A finite integral forces the gap to be finite almost
    everywhere on the actual jump set. *)
Lemma subgraph_core_coarea_tail_infinite_gap_null :
  HH [set x | jump x /\ gap x = +oo%E] = 0%E.
Proof.
pose V := [set x | jump x /\ gap x = +oo%E].
pose nu := measure_restrict HH jump.
pose u := partial_function_total gap.
have hI : is_measure_integral nu u (mu jump).
  apply: (@h15 jump subgraph_core_coarea_tail_jump_borel).
  exact: subset_refl.
have hMu := @current_open_ambient_variation_measure R h2 n d setT hV
  (bd T) hB.
have hLocal : (mu jump < +oo)%E.
  exact: le_lt_trans (measure_mono hMu (subsetT _)) hFin.
have eI := measure_upper_integral_unique
  (measure_upper_integral_specification nu u) hI.2.1.
have hIF : (measure_upper_integral nu u < +oo)%E by rewrite eI.
have hAE := @finite_upper_integral_below_infinity_almost R X nu
  (measure_restrict_is_measure hHH jump) u hIF.
have hNull : nu V = 0%E.
  apply: (measure_null_subset (measure_restrict_is_measure hHH jump) _ hAE).
  move=> x [_ hx] [a [ha hlt]].
  have eA : gap x = a := ha.
  by move: hlt; rewrite -eA hx ltxx.
have eV : jump `&` V = V.
  apply/seteqP; split=> x.
  - by move=> [_ hV'].
  by move=> [hJ hG]; split=> //; split.
by rewrite /nu /measure_restrict eV in hNull.
Qed.

(** Source for [subgraph_core_coarea_tail_finite_limits]: conclusion
    of Federer 4.5.9 (3), p. 494, after the high and low tail bounds
    from 4.5.4 and (13) and the infinite-gap bound from (15). *)
Theorem subgraph_core_coarea_tail_finite_limits :
  HH [set x | lam x = +oo%E] = 0%E ->
  HH [set x | upper x = -oo%E] = 0%E ->
  measure_almost_everywhere HH [set x |
    (lam x \is a fin_num) /\ (upper x \is a fin_num)].
Proof.
move=> hHigh hLow.
have hZero := measure_null_union hHH (measure_null_union hHH hHigh hLow)
  subgraph_core_coarea_tail_infinite_gap_null.
apply: (measure_null_subset hHH _ hZero)=> x hx.
change (~ ((lam x \is a fin_num) /\ (upper x \is a fin_num))) in hx.
change ((lam x = +oo%E \/ upper x = -oo%E) \/
  (jump x /\ gap x = +oo%E)).
case eL: (lam x); case eU: (upper x).
all: try solve [by left; left | by left; right].
all: try solve [exfalso; apply: hx; by rewrite eL eU !fin_numE].
all: right; by rewrite /subgraph_current_jump /= ?eL ?eU ?ltry ?ltNyr.
Qed.

End SubgraphCoreCoareaTailGap.
