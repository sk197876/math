(** Kolasiński, Lemma 10.13(2). Cover one class-one submanifold
    by countably many Lipschitz graph charts and use the smooth
    covering on the portion of the given set in each chart. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  FiniteCoordinates InnerSpaceCountableBase CountableBaseLindelof CountableDefaultEnumeration
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostUP
  CoveringFamilyUP MetricClosedBalls.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import SupportRectifiability ComparisonSmoothChartUnion ComparisonOrthogonalChart
  ComparisonSmoothChartIntersection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonSmoothManifoldCover.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation X d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation smooth := (@is_euclidean_smooth_submanifold R n m).
Variables (A M : set (X n)).

Theorem mk2_10_13_smooth_cover_manifold_intersection :
  (0 < m)%N -> (0 < l)%N -> @is_euclidean_submanifold R n m 1 M ->
  measure_measurable H A -> (H A < +oo)%E ->
  (forall k, (0 < k)%N -> measure_almost_everywhere_on H A
    [set z | @santilli_3_8_at_dimension R n m k (1/2) A z]) ->
  @mk2_has_countable_manifold_cover R n m smooth (A `&` M).
Proof.
move=> m0 l0 class_M measured_A finite_A approx_A.
pose extends O := exists B : set (X n), M `&` O `<=` B /\
  @mk2_has_countable_manifold_cover R n m smooth (A `&` B).
pose opens := [set O | open O /\ extends O].
have covers_M : M `<=` \bigcup_(O in opens) O.
  move=> b Mb.
  have [O [x [r [T [p [q [g [L [open_O [Ob [r0 [frame [lip [within inside]]]]]]]]]]]]]] :=
    @mk2_10_13_lipschitz_graph_chart R m l M b m0 class_M Mb.
  exists O; last exact Ob.
  split; first exact open_O.
  eexists; split; first exact within.
  exact: (@mk2_10_13_smooth_cover_chart_intersection R m l T p q A
    (@metric_open_ball R (X m) x r) g L m0 l0 frame (@metric_open_ball_open R (X m) x r)
    lip measured_A finite_A approx_A).
have [base is_base] := @inner_space_countable_open_base R (R_n R n) _ (@euclidean_inner_productP R n)
  n (@coordinate_basis R n) (@coordinate_basisP R n).
have [F [sub_F [countable_F covers_F]]] := @countable_base_open_subcover (X n) base M opens
  is_base (fun O h => h.1) covers_M.
have [O [each_O exhaust_O]] := @countable_default_enumeration [the choiceType of set (X n)] F set0 countable_F.
have chart j : exists B : set (X n), M `&` O j `<=` B /\
    @mk2_has_countable_manifold_cover R n m smooth (A `&` B).
  case: (each_O j)=> [Oj|empty]; first exact: (sub_F _ Oj).2.
  exists set0; split; first by rewrite empty setI0.
  exists set0; split; first exact: countable0.
  split; first by move=> B [].
  by rewrite setI0 /measure_almost_included set0D measure_empty //; exact: hausdorff_measure_is_measure.
have [B each_B] := choice chart.
have inside : A `&` M `<=` \bigcup_j (A `&` B j).
  move=> z [Az Mz]; have [D FD Dz] := covers_F z Mz.
  have [j same] := exhaust_O D FD.
  exists j=> //; split; first exact Az.
  by apply: (each_B j).1; rewrite same; split.
have covered : measure_almost_included H (A `&` M) (\bigcup_j (A `&` B j)).
  have empty : (A `&` M) `\` (\bigcup_j (A `&` B j)) = set0.
    by apply/seteqP; split=> [z [z_in z_out] | z []]; exact: z_out (inside z z_in).
  by rewrite /measure_almost_included empty measure_empty //; exact: hausdorff_measure_is_measure.
exact: (@mk2_10_13_join_smooth_chart_covers R n m nat (A `&` M) (fun j => A `&` B j) covered
  (fun j => (each_B j).2)).
Qed.

End ComparisonSmoothManifoldCover.
