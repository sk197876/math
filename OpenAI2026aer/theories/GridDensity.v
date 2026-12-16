(** OpenAI (2026), Lemma 6.2. The density relative to coordinate volume. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  intdiv topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricClosedBalls EuclideanCoordinateMetric RealMetricBackground
  DyadicScaleBounds GeometricPowerBounds
  EuclideanLebesgueDimensions MeasureUP MeasureBasic TopologicalBorel
  BorelRegularMeasureUP.
From HytonenKairema2012 Require Import AdjacentGridCover.
From OpenAI2026aer Require Import GridScale GridVolume GridBorel PackingDensities.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridDensity.
Variable R : realType.
Variable m : nat.
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation label := ({ffun 'I_m -> int}).
Local Notation idx := [the countType of (nat * label)%type].
Local Notation cube := (@aer_grid_cube R m).
Local Notation side := (@aer_grid_side R).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Variable mu : set Y -> \bar R.
Hypotheses (mm : is_measure mu) (bm : forall A, borel_set A -> measure_measurable mu A)
  (fm : (mu setT < +oo)%E).
Variable t : 'I_m -> int.

(** Source for [aer_grid_density]: blueprint eq:pk:cube-range
    and pk:packing. The denominator is the coordinate
    volume of the half-open cube. *)
Definition aer_grid_density (a : idx) :=
  fine (mu (cube t a))/(side a.1)^+m.

(** Source for [aer_grid_mass]: blueprint eq:pk:cube-range. *)
Lemma aer_grid_mass (a : idx) :
    mu (cube t a) = (aer_grid_density a*(side a.1)^+m)%:E.
Proof.
have vp := @aer_grid_volume_positive R m a.
rewrite /aer_grid_density divfK ?gt_eqF //.
symmetry; apply: fineK.
rewrite (ge0_fin_numE (measure_nonnegative mm _)).
exact (le_lt_trans (measure_mono mm (subsetT _)) fm).
Qed.

(** Source for [aer_grid_densities]: blueprint pk:packing.
    All cubes enter the test for high density. Only
    cubes given by witnesses need be marked. *)
Theorem aer_grid_densities :
    @aer_packing_densities Y idx (cube t) R setT aer_grid_density mu vol.
Proof.
have mv := euclidean_lebesgue_is_measure R m.
constructor=> //.
- move=> a _; have b := @aer_grid_borel R m t a.
  split; first exact (@bm _ b).
  exact (borel_regular_borel_measurable mv (euclidean_lebesgue_borel_regular R m) b).
move=> a _; exists ((side a.1)^+m); split.
- exact (@aer_grid_volume_positive R m a).
- exact (@aer_grid_volume R m t a).
exact (aer_grid_mass a).
Qed.
End GridDensity.
