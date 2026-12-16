(** OpenAI (2026), Lemma 6.2. The volume of a shifted cube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  intdiv topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricClosedBalls EuclideanCoordinateMetric RealMetricBackground
  DyadicScaleBounds GeometricPowerBounds
  EuclideanLebesgueHaar EuclideanLebesgueDimensions EuclideanLebesgueBoxes MeasureUP MeasureBasic
  MetricSubsetBackground InnerNorm InnerNormedTopology EuclideanCoordinateTopology
  TopologicalBorel BorelFamilyBasic BorelFunctionUP BorelFunctionBasic.
From HytonenKairema2012 Require Import AdjacentGridCover.
From OpenAI2026aer Require Import GridScale GridBorel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridVolume.
Variable R : realType.
Variable m : nat.
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation label := ({ffun 'I_m -> int}).
Local Notation cube := (@aer_grid_cube R m).
Local Notation side := (@aer_grid_side R).
Local Notation vol := (@euclidean_lebesgue_measure R m).

(** Source for [aer_grid_volume]: blueprint eq:pk:cube-range.
    The open and closed boxes with the same corners
    have equal coordinate volumes. *)
Lemma aer_grid_volume t a :
    vol (cube t a) = ((side a.1)^+m)%:E.
Proof.
pose c := @aer_grid_corner R m t a.
pose b i := c i+side a.1.
have pos i : c i <= b i by rewrite /b lerDl; exact (ltW (@aer_grid_side_positive R a.1)).
have lo := @euclidean_open_box R m c b pos.
have hi := @euclidean_closed_box R m c b pos.
have prod : (\prod_(i < m) (b i-c i)) = (side a.1)^+m.
  have eqn i : b i-c i = side a.1 by rewrite /b [c i+_]addrC addrK.
  by under eq_bigr do rewrite eqn; rewrite prodr_const card_ord.
rewrite prod in lo hi.
have mm := euclidean_lebesgue_is_measure R m.
apply/eqP; rewrite eq_le; apply/andP; split.
- rewrite -hi; apply: (@measure_mono R Y vol mm)=> x hx i.
  have /andP[l r] := hx i; by apply/andP; split=> //; exact (ltW r).
rewrite -lo; apply: (@measure_mono R Y vol mm)=> x hx i.
have /andP[l r] := hx i; by apply/andP; split=> //; exact (ltW l).
Qed.

(** Source for [aer_grid_volume_positive]: blueprint eq:pk:cube-range.
    The formula includes dimension zero. *)
Lemma aer_grid_volume_positive (a : nat * label) : 0 < (side a.1)^+m.
Proof. exact (exprn_gt0 m (@aer_grid_side_positive R a.1)). Qed.
End GridVolume.
