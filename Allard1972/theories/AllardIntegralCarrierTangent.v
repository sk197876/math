(** Allard (1972), 3.5(1)(b), p. 432. A finite measurable
    portion of the rectifiable carrier of an integral
    varifold has the same tangent as its weight, almost
    everywhere. Apply the density-zero restriction law
    on the overlaps with the original rectifiable pieces. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  MetricClosedBalls CoveringFamilyUP
  EuclideanClosedBallCompact HausdorffMeasure HausdorffClosedCoverAgreement RectifiableSetUP
  MeasureUP MeasureBasic MeasureRestriction MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  BorelRegularMeasureUP TopologicalBorel RadonMeasureUP MetricDensities
  PartialFunctionUP MeasureApproximateTangentUP FiniteMeasurableTangentRestriction
  NonnegativeSum.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardRectifiableSum AllardRectifiableSeries AllardRectifiableTangent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardIntegralCarrierTangent.
Variables (R : realType) (n k : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation H := (@hausdorff_measure R X k).
Local Notation cone mu x := (measure_approximate_tangent_cone (inner_norm_real_norm P) mu k x).
Local Notation tangent := (@approximate_tangent_plane R n k).

Theorem allard_integral_carrier_tangent (V : set GB -> \bar R) (A : set X) :
  is_integral_varifold V -> measure_measurable H A -> (H A < +oo)%E ->
  (forall B : set X, (H (A `&` B) <= varifold_weight V B)%E) ->
  measure_almost_everywhere_on H A
    (partial_function_agreement (tangent (varifold_weight V)) (tangent (measure_restrict H A))).
Proof.
move=> [varifold_V [c [E [Vs [positive_c rectifiable_E pieces weight_V]]]]]
  measurable_A finite_A domination.
pose cR i : R := (c i)%:R.
have positive_cR i : 0 < cR i by rewrite ltr0n.
pose mu := varifold_weight V.
have weight : mu = @rectifiable_sum_measure R n k cR E.
  exact: (rectifiable_varifold_weight rectifiable_E pieces weight_V).
have [measure_mu radon_mu] := allard_3_1 varifold_V.
have measure_H := @hausdorff_measure_is_measure R X k.
have regular_H := @hausdorff_measure_borel_regular R X k.
pose W : set X := \bigcup_i E i.
have outside_null : H (A `\` W) = 0%E.
  have h := domination (~` W).
  have mu_zero : mu (~` W) = 0%E.
    rewrite weight /rectifiable_sum_measure; apply: nonnegative_sum_zero=> i _.
    have -> : E i `&` (~` W) = set0.
      apply/seteqP; split=> x; last by [].
      by move=> [hx hn]; apply: hn; exists i.
    by rewrite (measure_empty measure_H) mule0.
  change (is_true ((H (A `\` W) <= mu (~` W))%E)) in h.
  rewrite mu_zero in h.
  by apply/eqP; rewrite eq_le h (measure_nonnegative measure_H).
pose good := partial_function_agreement (tangent mu) (tangent (measure_restrict H A)).
pose ball (j : nat) := @metric_closed_ball R X 0 j%:R.
pose overlap i j := A `&` (E i `&` ball j).
pose fail i j := overlap i j `\` [set x | inner_norm P x < j%:R -> good x].
have local_null i j : H (fail i j) = 0%E.
  have [rect_E_ball finite_E_ball] := (rectifiable_E i).2
    (ball j) (@euclidean_closed_metric_ball_compact R n 0 j%:R).
  have measurable_ball : measure_measurable H (ball j).
    exact: (@borel_regular_borel_measurable R X H measure_H regular_H (ball j)
      (closed_borel_set (@metric_closed_ball_closed R X 0 j%:R))).
  have measurable_E_ball := measure_measurable_intersection measure_H
    (rectifiable_E i).1 measurable_ball.
  have measurable_overlap := measure_measurable_intersection measure_H
    measurable_A measurable_E_ball.
  have from_A := @finite_measurable_subset_approximate_tangent_equal R k n A (overlap i j)
    measurable_A measurable_overlap (@subIsetl X A _) finite_A.
  have from_E := @finite_measurable_subset_approximate_tangent_equal R k n (E i `&` ball j)
    (overlap i j) measurable_E_ball measurable_overlap (@subIsetr X A _) finite_E_ball.
  have at_E : measure_almost_everywhere_on H (E i)
      (partial_function_agreement (tangent mu) (tangent (measure_restrict H (E i)))).
    have measure_series : is_measure (@rectifiable_sum_measure R n k cR E) by rewrite -weight.
    have radon_series : is_radon_measure (@rectifiable_sum_measure R n k cR E) by rewrite -weight.
    have h := @rectifiable_sum_tangent_agree R n k cR E positive_cR rectifiable_E measure_series radon_series i.
    by rewrite -weight in h.
  have both := measure_almost_everywhere_and measure_H
    (measure_almost_everywhere_and measure_H
      ((measure_almost_everywhere_on_implication _ _ _).1 from_A)
      ((measure_almost_everywhere_on_implication _ _ _).1 from_E))
    ((measure_almost_everywhere_on_implication _ _ _).1 at_E).
  apply: (measure_null_subset measure_H _ both)=> x [hx hn].
  move=> [[equal_A equal_E] agree_E]; apply: hn=> hball.
  have [S [graph_mu graph_E]] := agree_E hx.2.1.
  exists S; split; first exact: graph_mu.
  apply/approximate_tangent_planeE.
  rewrite -(equal_A hx) (equal_E hx)
    (@approximate_tangent_cone_closed_ball_local R n k (E i) j%:R x hball).
  exact: (@approximate_tangent_planeE R n k (measure_restrict H (E i)) x S).1 graph_E.
have all_bad : H (\bigcup_i \bigcup_j fail i j) = 0%E.
  apply: (measure_null_countable_union measure_H (countableP [set: nat]))=> i _.
  exact: (measure_null_countable_union measure_H (countableP [set: nat]) (fun j _ => local_null i j)).
apply: (measure_null_subset measure_H _ (measure_null_union measure_H outside_null all_bad)).
move=> x [hx hn]; case: (pselect (W x))=> [[i _ hi]|outside].
- right.
  pose j := Num.bound (inner_norm P x).
  have before_j : inner_norm P x < j%:R := archi_boundP (inner_norm_nonnegative P x).
  exists i; first exact: I; exists j; first exact: I.
  split; last by move=> h; exact: hn (h before_j).
  split=> //; split=> //.
  by rewrite /ball /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN; exact: ltW.
- exact: (or_introl (conj hx outside)).
Qed.

End AllardIntegralCarrierTangent.
