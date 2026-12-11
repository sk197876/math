(** Federer (1969), 4.1.28, p. 386. In the proof that (4) implies
    (3), Federer chooses one compact C whose injective Lipschitz
    image lies in B and leaves a set of arbitrarily small Hausdorff
    measure. Use the disjoint compact charts of 3.2.18, p. 255,
    and continuity of the finite measure on B. *)
From mathcomp Require Import all_boot all_order all_algebra functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanClosedSupportTubeNorm LipschitzUP LipschitzBasic
  MeasureUP MeasureFinitePrefixError SetSequenceDisjointification
  RectifiableSetUP HausdorffMeasure RectifiableCompactCharts
  RectifiableCompactChartsUP RectifiableCompactChartLaws RectifiableUnivalentCompactImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LargeChart.
Variable R : realType.
Variables m n : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation hBX := (@euclidean_inner_productP R m).
Local Notation hBY := (@euclidean_inner_productP R n).
Local Notation MX := (real_norm_metric_space (inner_norm_real_norm hBX)).
Local Notation MY := (real_norm_metric_space (inner_norm_real_norm hBY)).
Local Notation H := (@hausdorff_measure R (inner_metric_space hBY) m).
Local Notation Single := (@is_compact_univalent_lipschitz_image R m n).

(** Source for [uniform_compact_chart_single_image]: the compact charts
    of Federer 3.2.18, p. 255, are individual univalent charts of the
    kind used in 4.1.28, p. 386. *)
Lemma uniform_compact_chart_single_image (l : R) (C : set X) (f : X -> Y) :
  is_uniform_compact_rectifiable_chart l C f -> Single (f @` C).
Proof.
move=> hc; exists C, f.
split; first exact: (inner_norm_compact_topology_iff hBX C).1 (rectifiable_chart_compact hc).
split.
- apply: (@metric_lipschitz_of_bound R MX MY setT f l).
  exact (rectifiable_chart_global_bound hc).
- split; last by [].
  exact: uniform_compact_chart_injective hc.
Qed.

(** Source for [rectifiable_large_univalent_chart]: the choice of
    C and f with f(C) contained in B and small H^m(B minus f(C))
    in the proof of Federer 4.1.28, p. 386. *)
Theorem rectifiable_large_univalent_chart (B : set Y) (epsilon : R) :
  (0 < m)%N -> is_measure_m_rectifiable H m B -> measure_measurable H B ->
  0 < epsilon ->
  exists (C : set X) (f : X -> Y),
    @compact MX C /\ @is_metric_lipschitz R MX MY setT f /\
    (forall x y, C x -> C y -> f x = f y -> x = y) /\
    f @` C `<=` B /\ (H (B `\` (f @` C)) < epsilon%:E)%E.
Proof.
move=> hm hB hMeas hEps.
have hTwo : (1:R) < 1+1 by rewrite ltrDl ltr01.
have [K [g [hCharts [hDis hNull]]]] :=
  @federer_3_2_18 R m n (1+1) B hB hMeas hTwo.
pose E i := g i @` K i.
have hSingle i : Single (E i).
  exact: uniform_compact_chart_single_image (hCharts i).1.
have hEM i : measure_measurable H (E i).
  apply: (@rectifiable_chart_piece_measurable R m n (1+1) B (E i)).
  split; first exact: (hCharts i).2.
  by exists (K i), (g i); split; first exact: (hCharts i).1.
have hLimit : (H (B `\` \bigcup_i E i) < epsilon%:E)%E.
  by rewrite /E hNull lte_fin.
have [N hError] := @measure_finite_prefix_error R (inner_metric_space hBY) H
  (@hausdorff_measure_is_measure R (inner_metric_space hBY) m) B E epsilon%:E
  hMeas hB.2 hEM hLimit.
have hPrefix j : Single (set_sequence_prefix E j).
  elim: j => [|j IH].
  - rewrite set_sequence_prefix_zero.
    have hEmpty := @empty_uniform_compact_chart R m n (1+1) (le_trans (@ler01 R) (ltW hTwo)).
    have := uniform_compact_chart_single_image hEmpty.
    by rewrite image_set0.
  - rewrite set_sequence_prefix_succ.
    apply: (@compact_univalent_lipschitz_image_union R m n _ _ hm _ IH (hSingle j)).
    move=> y [i hi hy] hj.
    have hij : i != j by rewrite neq_ltn hi.
    exact: (@hDis i j hij y hy hj).
have [C [f [hc [hf [hi hRange]]]]] := hPrefix N.
exists C, f; split; first exact: hc.
split; first exact: hf.
split; first exact: hi.
rewrite hRange; split; last exact: hError.
move=> y [i _ hy]; exact: ((hCharts i).2 y hy).
Qed.
End LargeChart.
