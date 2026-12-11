(** Federer 4.1.31(1)–(2), pp. 389–390. Auxiliary counterexample in
    the project errata: the smooth graph y = sin(1/x), 0<x<1, has
    infinite Hausdorff length in a compact subset of the stated open
    rectangle. Each disjoint vertical strip projects onto [0,1]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology
  num_normedtype pseudometric_normed_Zmodule normed_module lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanRealPlane EuclideanRealPlaneTopology EuclideanCantorProduct CantorSquareCompactMass
  RealMetricBackground RealTrigonometrySealed ReciprocalSineComponentCycles
  MetricCartesianProductUP LipschitzUP NormMetricScaleContinuity HausdorffMeasure
  HausdorffClosedCoverAgreement HausdorffLipschitzImages RealHausdorffLebesgue
  LebesgueScalarMeasure BorelRegularMeasureUP TopologicalBorel MeasureUP
  MeasureBasic MeasureDisjointIntersectionSum NonnegativeSum NonnegativeSumConstant.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section Length.
Variable R : realType.
Local Notation E := ([the metricType R of inner_metric_space (@euclidean_inner_productP R 2)]).
Local Notation L := ([the metricType R of real_line_metric R]).
Local Notation fstp := (@euclidean_real_plane_first R).
Local Notation sndp := (@euclidean_real_plane_second R).
Local Notation pair := (@euclidean_real_plane_pair R).
Local Notation H := (@hausdorff_measure R E 1).
Local Notation HL := (@hausdorff_measure R L 1).
Local Notation sine := (@RealTrigonometry.sine R).

(** Source for [reciprocal_sine_component]: the independent graph
    testing the global interpretation of 4.1.31(2), p. 389. *)
Definition reciprocal_sine_component : set E :=
  [set z | (0 < fstp z < 1)%R /\ sndp z = sine ((fstp z)^-1)].

(** Source for [reciprocal_sine_component_box]: a compact test set for
    the local finiteness required in 4.1.31(1), p. 389. *)
Definition reciprocal_sine_component_box : set E :=
  euclidean_cantor_product `[0%R, (1/2)%R] `[(-1)%R, 1%R].

(** Source for [reciprocal_sine_component_box_compact]: this rectangle
    lies strictly inside (-1,1) x (-2,2), as required for a compact
    test of 4.1.31(1), p. 389. *)
Lemma reciprocal_sine_component_box_compact :
  compact reciprocal_sine_component_box /\
  reciprocal_sine_component_box `<=` [set z | (-1 < fstp z < 1)%R /\ (-2 < sndp z < 2)%R].
Proof.
split; first exact: (euclidean_cantor_product_compact (@segment_compact R 0 (1/2)) (@segment_compact R (-1) 1)).
move=> z [hx hy].
change (is_true (0 <= fstp z <= 1/2)) in hx.
change (is_true (-1 <= sndp z <= 1)) in hy.
move/andP: hx=> [hx0 hx1]; move/andP: hy=> [hy0 hy1].
change ((-1 < fstp z < 1) /\ (-2 < sndp z < 2)).
have hHalf : (1/2 < 1 :> R) by rewrite ltr_pdivrMr // mul1r ltr1n.
split; apply/andP; split; lra.
Qed.

(** Source for [reciprocal_sine_component_box_length]: the length
    hypothesis of 4.1.31(1), p. 389, fails on the example's compact
    rectangle. The measure identity allows arbitrary test sets, so the
    argument uses just the disjointness and measurability of the strips. *)
Theorem reciprocal_sine_component_box_length :
  H (reciprocal_sine_component_box `&` reciprocal_sine_component) = +oo%E.
Proof.
pose G := reciprocal_sine_component_box `&` reciprocal_sine_component.
have [a [b [hab [hSep hCross]]]] := reciprocal_sine_component_cycles R.
pose F k := fstp @^-1` `[a k,b k].
have ht := @euclidean_real_plane_is_metric_product R.
have hH := @hausdorff_measure_is_measure R E 1.
have hCont : continuous (fun z:E => (fstp z : real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R E L fstp 1 (@ler01 R)) => z w.
  exact: (metric_product_first_nonexpanding ht).2 z w Logic.I Logic.I.
have hMeas k : measure_measurable H (F k).
  apply: (borel_regular_borel_measurable hH (@hausdorff_measure_borel_regular R E 1)).
  apply: closed_borel_set.
  change (@closed E (fstp @^-1` `[a k,b k])).
  exact ((@continuous_closedP E L fstp).1 hCont _
    (compact_closed (@metric_hausdorff R L) (@segment_compact R (a k) (b k)))).
have hDisj i j : i != j -> forall z, F i z -> F j z -> False.
  move=> hij z hzi hzj.
  change (is_true (a i <= fstp z <= b i)) in hzi.
  change (is_true (a j <= fstp z <= b j)) in hzj.
  move/andP: hzi=> [hai hbi]; move/andP: hzj=> [haj hbj].
  have [hl|he|hg] := ltngtP i j.
  - have h := hSep i j hl; lra.
  - have h := hSep j i he; lra.
  - by rewrite hg eqxx in hij.
have hMass k : (1 <= H (F k `&` G))%E.
  have hImage : `[0%R, 1%R] `<=` sndp @` (F k `&` G).
    move=> y hy; change (is_true (0 <= y <= 1)) in hy.
    move/andP: hy=> [hy0 hy1].
    have [x [hxlo [hxhi hsin]]] := hCross k y hy0 hy1.
    have [ha [_ hb]] := hab k.
    have hx : 0 < x := lt_le_trans ha hxlo.
    have hhalf : x <= 1/2 := le_trans hxhi hb.
    have hHalfOne : (1/2 < 1 :> R) by rewrite ltr_pdivrMr // mul1r ltr1n.
    exists (pair x y); last exact: (metric_product_second_pair ht x y).
    split.
    - change (is_true (a k <= fstp (pair x y) <= b k)).
      by rewrite (metric_product_first_pair ht); apply/andP; split.
    - split.
      + change ((0 <= fstp (pair x y) <= 1/2) /\ (-1 <= sndp (pair x y) <= 1)).
        rewrite (metric_product_first_pair ht) (metric_product_second_pair ht).
        have hNeg : (-1 <= 0 :> R) by lra.
        split; apply/andP; [exact: conj (ltW hx) hhalf|exact: conj (le_trans hNeg hy0) hy1].
      + change ((0 < fstp (pair x y) < 1) /\ sndp (pair x y) = sine ((fstp (pair x y))^-1)).
        rewrite (metric_product_first_pair ht) (metric_product_second_pair ht).
        split; last exact: esym hsin.
        apply/andP; exact: conj hx (le_lt_trans hhalf hHalfOne).
  have hOne : HL `[0%R,1%R] = (1:R)%:E.
    by rewrite real_hausdorff_measure_one_lebesgue (lebesgue_scalar_segment (@ler01 R)) subr0.
  have hLower := measure_mono (@hausdorff_measure_is_measure R L 1) hImage.
  have hUpper := @hausdorff_lipschitz_image_bound R E L sndp 1%R 1%N
    (metric_product_second_nonexpanding ht) (F k `&` G).
  rewrite hOne in hLower; rewrite expr1 mul1e in hUpper.
  exact: le_trans hLower hUpper.
have hAll := @measure_disjoint_union_intersection_sum R E H F hH hMeas hDisj G.
have hLower : (nonnegative_sum setT (fun _ : nat => (1:R)%:E) <=
  nonnegative_sum setT (fun i => H (F i `&` G)))%E.
  apply: nonnegative_sum_mono => i _; exact: hMass i.
rewrite (nonnegative_sum_infinite_constant (@ltr01 R) infinite_nat) -hAll in hLower.
have hSub : (\bigcup_i F i) `&` G `<=` G by move=> z [_ hz].
have hMax := le_trans hLower (measure_mono hH hSub).
apply/eqP; rewrite eq_le; apply/andP; split; [exact: leey|exact hMax].
Qed.
End Length.
