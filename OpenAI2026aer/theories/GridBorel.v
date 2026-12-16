(** OpenAI (2026), Lemma 6.2. The dyadic cubes are Borel sets. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  intdiv topology set_interval normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricClosedBalls EuclideanCoordinateMetric RealMetricBackground
  DyadicScaleBounds GeometricPowerBounds
  EuclideanLebesgueHaar EuclideanLebesgueBoxes MeasureUP MeasureBasic
  MetricSubsetBackground InnerNorm InnerNormedTopology EuclideanCoordinateTopology
  TopologicalBorel BorelFamilyBasic BorelFunctionUP BorelFunctionBasic.
From HytonenKairema2012 Require Import AdjacentGridCover.
From OpenAI2026aer Require Import GridScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridBorel.
Variable R : realType.
Variable m : nat.
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation label := ({ffun 'I_m -> int}).
Local Notation line := (real_line_metric R).
Local Notation cube := (@aer_grid_cube R m).

(** Source for [aer_grid_corner]: blueprint pk:reverse,
    construction of the grids. The index incorporates
    the generation and the integer translates. *)
Definition aer_grid_corner (t : 'I_m -> int) (a : nat * label) (i : 'I_m) :=
  @aer_grid_side R a.1 *
    ((a.2 i)%:~R + (if ~~ odd a.1 then 1 else -1)*(t i)%:~R/3).

(** Source for [aer_grid_borel]: blueprint eq:pk:reverse-fraction.
    The two coordinate half-spaces are closed, so their
    difference is Borel. *)
Lemma aer_grid_borel t a : borel_set (cube t a).
Proof.
pose c := aer_grid_corner t a.
pose s := @aer_grid_side R a.1.
pose A i := [set x : Y | c i <= x i < c i+s].
have ge i (u : R) : closed [set x : Y | u <= x i].
  apply: (@preimage_closed Y line (fun x => x i) [set y | u <= y]).
  - by move=> x _; exact (@euclidean_coordinate_continuous R m i x).
  exact: closed_ge.
have ba i : borel_set (A i).
  have eqn : A i = [set x : Y | c i <= x i] `\` [set x : Y | c i+s <= x i].
    apply/seteqP; split=> x.
    + move=> /andP[xp xl]; split; first exact xp.
      by move=> h; rewrite ltNge h in xl.
    by move=> [xp xl]; rewrite /A /= xp ltNge; apply/negP.
  rewrite eqn; apply: borel_set_difference; apply: closed_borel_set; exact: ge.
have eqn : cube t a = ~` (\bigcup_i (~` A i)).
  apply/seteqP; split=> x.
  - by move=> hx [i _ hi]; exact (hi (hx i)).
  move=> hx i; apply: contrapT=> bad; apply: hx; by exists i.
rewrite eqn; apply: borel_set_complement.
apply: borel_set_countable_union; first exact: countableP.
by move=> i _; exact: borel_set_complement (ba i).
Qed.
End GridBorel.
