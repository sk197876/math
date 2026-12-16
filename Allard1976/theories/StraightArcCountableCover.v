(** Allard and Almgren (1976), 3(2)--(4), p. 90. The
    neighbourhoods with straight-segment weight form an open
    cover of the good points. A countable subcover carries
    the weight on the stationary region. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology cardinality.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  CoveringFamilyUP MetricClosedBalls HausdorffMeasure PositiveRadiusLimits MeasureUP MeasureBasic BorelRegularMeasureUP
  MeasureRestriction MeasurePushforward MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP MeasureSupport
  RealMetricBackground CountableBaseLindelof EuclideanLebesgueHaar EuclideanSubmanifoldUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures.

From Allard1976 Require Import StraightArcDefinition StraightArcSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StraightArcCountableCover.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation G := (projection_grassmann R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Local Notation B := (@metric_open_ball R X).
Local Notation H := (@hausdorff_measure R X 1).
Local Notation arc := (@allard_almgren_3_open_segment R n).

Definition allard_almgren_3_relative_straight_arc (mu : set X -> \bar R) (U D : set X) :=
  exists (x y a : X) (r : R), x != y /\ B a r `<=` U /\
    D=arc x y `&` B a r /\ relatively_open_set (measure_support mu) D.

Variables (V : set GB -> \bar R) (U : set X).
Local Notation mu := (varifold_weight V).
Local Notation cut a r := (measure_restrict V (pi @^-1` B a r)).

Theorem allard_almgren_3_countable_straight_arc_carrier :
  is_varifold V ->
  measure_almost_everywhere_on mu U [set a | forall s : R, 0 < s ->
    exists (r : real_line_metric R) (x y : X) (d : R) (T : G),
      0 < r < s /\ B a r `<=` U /\ x != y /\ 0 < d /\ (set_val T : Hom E E) (y-x)=y-x /\
      forall A : set GB, cut a r A =
        (d%:E * H (arc x y `&` (fun z : X => ((z,T) : GB)) @^-1` A))%E] ->
  exists C : set (set X),
    countable C /\ (forall A, C A -> allard_almgren_3_relative_straight_arc mu U A) /\
    mu (U `\` (\bigcup_(A in C) A))=0%E.
Proof.
move=> is_V good_ae.
have [measure_mu _] := allard_3_1 is_V.
pose W := [set O : set X | open O /\ exists D, allard_almgren_3_relative_straight_arc mu U D /\ mu (O `\` D)=0%E].
pose good := \bigcup_(O in W) O.
have good_full : mu (U `\` good)=0%E.
  apply: (measure_null_subset measure_mu _ good_ae)=> a [Ua off].
  split; first exact Ua.
  move=> segment; apply: off.
  have [r [x [y [d [T [radius [sub [diff [d0 [_ eq_cut]]]]]]]]]] := segment 1 ltr01.
  have [r0 _] := andP radius.
  exists (B a r); last by rewrite /metric_open_ball /mkset mdistxx.
  have open_ball := metric_open_ball_open a r.
  split; first exact open_ball.
  pose D := arc x y `&` B a r.
  exists D.
  have mass A : A `<=` B a r -> mu A = (d%:E * H (arc x y `&` A))%E.
    move=> inside.
    have value := eq_cut (pi @^-1` A).
    rewrite /measure_restrict in value.
    have split_ball : pi @^-1` B a r `&` pi @^-1` A = pi @^-1` A.
      by apply/seteqP; split=> z; [move=> [_ hz]|move=> hz; split; first exact: inside _ hz].
    by rewrite split_ball in value.
  split.
  - exists x,y,a,r; split; first exact diff.
    split; first exact sub.
    split; first reflexivity.
    exists (B a r `\` [set x; y]); split.
    + apply: openI open_ball _; apply: closed_openC; apply: closedU;
        exact: accessible_closed_set1 (hausdorff_accessible (@metric_hausdorff R X)) _.
    exact: (@allard_almgren_3_straight_arc_relative_support R n x y diff mu (B a r) d open_ball measure_mu d0 mass).
  rewrite (@mass (B a r `\` D) (fun _ hz => hz.1)).
  have empty : arc x y `&` (B a r `\` D) = set0.
    by apply/seteqP; split=> z; [move=> [z_arc [z_ball outside]]; exact: False_rect _ (outside (conj z_arc z_ball))|case].
  by rewrite empty (measure_empty (@hausdorff_measure_is_measure R X 1)) mule0.
have [base base_law] := @euclidean_countable_open_base R n.
have cover_good : good `<=` \bigcup_(O in W) O by [].
have [W' [W'_W [W'_countable W'_good]]] :=
  @countable_base_open_subcover X base good W base_law (fun O h => h.1) cover_good.
have choose_arcs O : exists A : set X, W' O ->
    allard_almgren_3_relative_straight_arc mu U A /\ mu (O `\` A)=0%E.
  case: (pselect (W' O))=> [O_W'|outside]; last by exists set0; move=> /outside.
  have [_ [D data]] := W'_W O O_W'.
  by exists D.
have [A arc_law] := choice choose_arcs.
pose C := A @` W'.
exists C; split; first exact: sub_countable (card_image_le _ _) W'_countable.
split; first by move=> D [O O_W' <-]; exact: (arc_law O O_W').1.
have inclusion : U `\` (\bigcup_(D in C) D) `<=` (U `\` good) `|` \bigcup_(O in W') (O `\` A O).
  move=> z [Uz excluded]; case: (pselect (good z))=> [z_good|away]; last by left.
  right; have [O O_W' zO] := W'_good z z_good.
  exists O=> //; split=> // zA; apply: excluded.
  by exists (A O); first exists O.
apply: (measure_null_subset measure_mu inclusion).
apply: (measure_null_union measure_mu good_full).
apply: (@measure_null_countable_union R X [the choiceType of set X] mu measure_mu _ _ W'_countable).
by move=> O O_W'; exact: (arc_law O O_W').2.
Qed.

End StraightArcCountableCover.
