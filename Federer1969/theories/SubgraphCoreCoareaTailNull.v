(** Federer (1969), 4.5.9 (3), p. 494. For a compactly supported
    normal top density, the small-perimeter phases give the two
    same-sign null sets by 4.5.4 or the point-mass gap. The gap
    identity of (15) then gives finiteness of both limits. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  NormOpenDomainLaws MetricClosedBalls MetricDensities
  EuclideanLebesgueDimensions
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed NormalTopCoefficient NormalCurrentsUP
  CurrentMassSealed EuclideanCharacteristicCurrent NonnegativeSum
  HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction
  MeasureIntegralUP PartialFunctionBasic TopologicalBorel
  SubgraphCurrentHead SubgraphCurrentStatement
  SubgraphCoreCoareaTail SubgraphCoreCoareaTailGap
  SubgraphCoreCoareaTailHausdorff SubgraphCoreCoareaTailZeroPhase
  SubgraphCoreCoareaTailPerimeters.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreCoareaTailCoverLaw.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable k : nat.
Local Notation m := k.+1.
Local Notation n := k.+2.
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hP).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior
  R (R_n R n) (inner_norm hP) x).
Local Notation bd := (@current_boundary R h2 n m setT hFull).
Local Notation char A hA := (@euclidean_characteristic_current R h2 n A hA).
Local Notation coarea_cost := (@CurrentMass.value R h2 n m setT hFull).

(** Source for [subgraph_core_coarea_tail_perimeter_cover_law]:
    the actual countable ball covering and positive perimeter
    coefficient of Federer 4.5.4, p. 477, used in (3) on p. 494. *)
Definition subgraph_core_coarea_tail_perimeter_cover_law (constant : R -> R) :=
  (forall t, 0 < t -> 0 < constant t) /\
  forall (A : set X) (hA : measure_measurable Leb A) (t : R),
    (Leb A < +oo)%E -> 0 < t -> t < 1 / 2 ->
    (forall x, A x ->
      (t%:E < upper_metric_density n (measure_restrict Leb A) x)%E) ->
    exists (S : set X) (r : X -> R), countable S /\ S `<=` A /\
      (forall x, S x -> 0 < r x) /\
      A `<=` \bigcup_(x in S) metric_closed_ball x (r x) /\
      (nonnegative_sum S (fun x => ((r x)^+m)%:E) <=
        (constant t)%:E * coarea_cost (bd (char A hA)))%E.

End SubgraphCoreCoareaTailCoverLaw.

(** Source for [subgraph_core_coarea_tail_perimeter_nullity]: the
    Hausdorff nullity step in Federer 4.5.9 (3), p. 494, by the
    covering theorem 4.5.4 and its separate degree-one argument. *)
Lemma subgraph_core_coarea_tail_perimeter_nullity (R : realType)
    (h2 : (1 + 1 : R) != 0)
    (hCovers : forall k, exists c,
      @subgraph_core_coarea_tail_perimeter_cover_law R h2 k c) d
    (B : set (inner_metric_space (@euclidean_inner_productP R d.+1))) :
  @subgraph_core_coarea_tail_small_perimeter_phases R h2 d B ->
  @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R d.+1))
    d B = 0%E.
Proof.
case: d B=> [|k] B hPhases.
- have [A [hA [hFinite [hBA [hDen [hRect hSmall]]]]]] := hPhases 1 ltr01.
  have hEmpty := @subgraph_core_coarea_tail_zero_phase_empty R h2 A hA
    hFinite hDen hRect hSmall.
  have hm := @hausdorff_measure_is_measure R
    (inner_metric_space (@euclidean_inner_productP R 1)) 0.
  exact: (measure_null_subset hm (subset_trans hBA hEmpty) (measure_empty hm)).
apply: (@subgraph_core_coarea_tail_small_ball_covers_null R
  (inner_metric_space (@euclidean_inner_productP R k.+2)) k.+1 B).
move=> e he.
pose t : R := 1 / 4.
have ht : 0 < t by rewrite /t divr_gt0 ?ltr01 ?ltr0n.
have htHalf : t < 1 / 2 by rewrite /t; lra.
have [constant [hPositive hCover]] := hCovers k.
pose c := constant t.
have hc : 0 < c := hPositive t ht.
have hec : 0 < e / c by rewrite divr_gt0.
have [A [hA [hFinite [hBA [hDen [_ hSmall]]]]]] := hPhases (e / c) hec.
have hTE : (t%:E < (1/2 : R)%:E)%E by rewrite lte_fin.
have hUpper x hx := lt_le_trans hTE (hDen x hx).
have [S [r [hCount [_ [hPos [hCov hCost]]]]]] :=
  hCover A hA t hFinite ht htHalf hUpper.
exists S, r; split; first exact: hCount.
split; first exact: hPos.
split; first exact: subset_trans hBA hCov.
apply: le_lt_trans hCost _.
have eCancel : (c%:E * (e / c)%:E = e%:E)%E.
  by rewrite -EFinM mulrC (mulfVK (lt0r_neq0 hc)).
by rewrite -eCancel lte_pmul2l ?fin_numE ?lte_fin.
Qed.

Section SubgraphCoreCoareaTailNull.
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

(** Source for [subgraph_core_coarea_tail_compact_finite_limits]:
    the compact-support case of Federer 4.5.9 (3), p. 494, using
    the actual variation identity stated in (15). *)
Theorem subgraph_core_coarea_tail_compact_finite_limits
    (T : C) (f : X -> R) (K : set EZ)
    (hHyp : @subgraph_current_hypotheses R h2 n T f)
    (hN : @is_normal_current R h2 n setT hV n T)
    (hB : rep (bd T)) : compact K -> (forall x, ~ K x -> f x = 0) ->
  (forall A : set EZ, borel_set A -> A `<=` subgraph_current_jump f ->
    is_measure_integral (measure_restrict HH A)
      (partial_function_total (fun x =>
        (subgraph_current_upper f x - subgraph_current_lower f x)%E))
      (@CurrentOpenAmbientVariation.value R h2 n d setT hV (bd T) hB A)) ->
  measure_almost_everywhere HH [set x : X |
    (subgraph_current_lower f x \is a fin_num) /\
    (subgraph_current_upper f x \is a fin_num)].
Proof.
move=> hK hOff hGap.
have hF := @subgraph_core_coarea_tail_normal_boundary_finite R h2 d T hN hB.
apply: (@subgraph_core_coarea_tail_finite_limits R d f h2 T hB hF hGap).
- apply: (@subgraph_core_coarea_tail_perimeter_nullity R h2 hCovers d).
  apply: (@subgraph_core_coarea_tail_small_perimeters R h2 d f T hHyp hN
    K hK hOff); by left.
apply: (@subgraph_core_coarea_tail_perimeter_nullity R h2 hCovers d).
apply: (@subgraph_core_coarea_tail_small_perimeters R h2 d f T hHyp hN
  K hK hOff); by right.
Qed.

End SubgraphCoreCoareaTailNull.
