(** Federer (1969), 4.5.9 (3), p. 494. The full-density phases of
    the level sets have the same characteristic currents as the
    original measurable phases and meet the density hypothesis of
    4.5.4. The same-sign infinite-limit points lie in these phases. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLebesgueDimensions EuclideanApproximateContext
  EuclideanClosedBallVolume EuclideanBallVolume MetricClosedBalls
  CenteredBallRelations EuclideanZeroDensitySmallMass
  PartialFunctionUP MeasureSetDensity MeasureDensityPoints DensityMeasurableSets
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureHullNullTransfer MetricDensities PositiveRadiusLowerApproximation
  SubgraphHeightSliceGeometry SubgraphCurrentHead SubgraphCurrentBorel
  SubgraphCoreDensityThreshold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreCoareaTailPhase.
Variable R : realType.
Variable n : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of X]).
Local Notation Q A := (measure_density_complement_zero_points Leb V A).

(** Source for [subgraph_core_coarea_tail_full_phase]: the use of
    full-density representatives of the phases in Federer 4.5.9 (3),
    p. 494. The two set differences are null by 2.9.11. *)
Lemma subgraph_core_coarea_tail_full_phase (A : set X) :
  measure_measurable Leb A -> measure_measurable Leb (Q A) /\
  Leb A = Leb (Q A) /\
  measure_almost_everywhere Leb [set x | A x <-> Q A x].
Proof.
move=> hA.
have [hQ [hQA [_ hAQ]]] := density_complement_zero_points_conclusions A
  (@euclidean_approximate_context R n).
have hN := measure_null_union hm (hAQ.1 hA) hQA.
have hAE : measure_almost_everywhere Leb [set x | A x <-> Q A x].
  apply: (measure_null_subset hm _ hN)=> x hx.
  case: (pselect (A x))=> hAx.
  - left; split=> // hQx; exact: hx (conj (fun _ => hQx) (fun _ => hAx)).
  right; split=> //; apply: contrapT=> hQx.
  exact: hx (conj (fun h => False_ind _ (hAx h))
    (fun h => False_ind _ (hQx h))).
have hMeasure := @measure_agreeing_sets_intersection_value
  R X Leb A (Q A) setT hm hAE.
rewrite !setTI in hMeasure.
by split=> //; split.
Qed.

(** Source for [subgraph_core_coarea_tail_phase_upper_density]: a
    full-density phase satisfies the strict positive upper density
    condition of 4.5.4 used in the proof of Federer 4.5.9 (3), p. 494. *)
Lemma subgraph_core_coarea_tail_phase_upper_density (A : set X) (x : X) :
  measure_measurable Leb A -> Q A x ->
  ((1/2 : R)%:E <= upper_metric_density n (measure_restrict Leb (Q A)) x)%E.
Proof.
move=> hA hx.
have [_ [_ hAE]] := subgraph_core_coarea_tail_full_phase hA.
have eQ : measure_restrict Leb (Q A) = measure_restrict Leb A.
  apply: funext=> B; rewrite /measure_restrict [Q A `&` B]setIC [A `&` B]setIC.
  exact: esym (@measure_agreeing_sets_intersection_value
    R X Leb A (Q A) B hm hAE).
have hx0 : partial_function_graph (measure_set_density Leb V (~` A)) x 0 := hx.
have hQuarter : (0 < (1 / 4 : R)) by rewrite divr_gt0 ?ltr01 ?ltr0n.
have [delta [hDelta hSmall]] := euclidean_zero_density_small_mass hx0 hQuarter.
rewrite eQ.
apply: le_trans _ (metric_densities_ordered n (measure_restrict Leb A) x).
apply: (@positive_radius_lower_eventual_bound R
  (metric_ball_density n (measure_restrict Leb A) x) _ delta hDelta).
move=> r /andP[hr hrDelta].
have hp := metric_ball_density_denominator_positive n hr.
pose B := metric_closed_ball x r.
pose v := euclidean_unit_ball_volume R n * r^+n.
have eB : Leb B = v%:E := euclidean_closed_ball_normalized_volume x (ltW hr).
have hF (D : set X) : Leb (D `&` B) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hm _)).
  apply: le_lt_trans (measure_mono hm (fun y (hy : (D `&` B) y) => hy.2)) _.
  by rewrite eB ltry.
have eA := fineK (hF A).
have eAc := fineK (hF (~` A)).
have hSplit := hA B.
rewrite setDE [B `&` A]setIC [B `&` ~` A]setIC
  eB -eA -eAc -EFinD in hSplit.
have eSplit := EFin_inj hSplit.
have hLT : (Leb ((~` A) `&` B) < (1/4 : R)%:E * Leb B)%E :=
  hSmall r hr hrDelta.
rewrite -eAc eB -EFinM lte_fin in hLT.
have hV : 0 < v := hp.
have hLower : (1/2 : R) * v <= fine (Leb (A `&` B)) by lra.
rewrite /metric_ball_density /measure_restrict -/B -/v -eA inver
  (gt_eqF hV) -EFinM.
by rewrite lee_fin ler_pdivlMr.
Qed.

(** Source for [subgraph_core_coarea_tail_high_phase]: for every
    finite height the lower-plus-infinity locus belongs to the
    full-density upper phase, as in Federer 4.5.9 (3), p. 494. *)
Lemma subgraph_core_coarea_tail_high_phase (f : X -> R) (s : R) x :
  subgraph_current_lower f x = +oo%E ->
  Q (@subgraph_height_superlevel R n f s) x.
Proof.
move=> hx.
have hLess : (s%:E < subgraph_current_lower f x)%E by rewrite hx ltry.
have hDensity := @subgraph_core_lower_threshold_density R n f x s hLess.
have e : ~` (@subgraph_height_superlevel R n f s) = [set z | f z < s].
  apply/seteqP; split=> z; rewrite /subgraph_height_superlevel /= leNgt.
  - move=> h; apply/negP=> hz; apply: h; exact/negP.
  by move=> h /negP hn; apply: hn.
rewrite /measure_density_complement_zero_points /= e.
exact: hDensity.
Qed.

(** Source for [subgraph_core_coarea_tail_low_phase]: the upper-minus-
    infinity locus lies in the full-density lower phase; this is the
    sign-reversed application in Federer 4.5.9 (3), p. 494. *)
Lemma subgraph_core_coarea_tail_low_phase (f : X -> R) (s : R) x :
  subgraph_current_upper f x = -oo%E ->
  Q (~` (@subgraph_height_superlevel R n f s)) x.
Proof.
move=> hx.
have hLess : (subgraph_current_upper f x < (s - 1)%:E)%E.
  by rewrite hx ltNyr.
have hDensity := @subgraph_core_upper_threshold_density R n f x (s - 1) hLess.
rewrite /measure_density_complement_zero_points /= setCK.
apply: (@subgraph_current_zero_density_mono R n _ _ x) _ hDensity.
have hs : s - 1 < s by rewrite ltrBlDr ltrDl ltr01.
move=> y hy; exact: lt_le_trans hs hy.
Qed.

End SubgraphCoreCoareaTailPhase.
