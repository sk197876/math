(** Calderón–Zygmund (1952), Chapter I, Lemma 1, pp. 91–92.
    The cells for a compactly supported finite measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import TopologicalBorel BorelFamilyBasic.

From CalderonZygmund1952 Require Import StoppingRadii StoppingCover
  StoppingPartition StoppingMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StoppingCells.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Variables (mu : set X -> \bar R) (K : set X) (t h : R).

(** Source for [cz_cells]: blueprint lem:split, eq:split:mean
    to eq:split:sum. Keep the disjoint reference balls and the
    Borel partition of K as separate families. *)
Record cz_cells (I : finType) (a : I -> X) (r w : I -> R) (A : I -> set X) : Prop := {
  cz_centre_in : forall i, K (a i);
  cz_radius : forall i, cz_stopping_ball mu t h (a i) (r i);
  cz_disjoint : forall i j, i <> j -> B (a i) (r i) `&` B (a j) (r j) = set0;
  cz_borel : forall i, borel_set (A i);
  cz_inside : forall i, A i `<=` B (a i) (5*r i);
  cz_unique : forall i j x, A i x -> A j x -> i = j;
  cz_partition : (\bigcup_i A i) = K;
  cz_weight : forall i, mu (A i) = (w i)%:E;
  cz_weight_bound : forall i, 0 <= w i <= t*(8*r i)^+m;
  cz_total : mu K = (\sum_i w i)%:E
}.

(** Source for [cz_measure_cells]: blueprint lem:split,
    eq:split:mean to eq:split:sum. Monotonicity bounds the
    weight by the mass of the eightfold enlargement. *)
Theorem cz_measure_cells (M : R) :
  (0 < m)%N -> is_measure mu -> (forall E, borel_set E -> measure_measurable mu E) ->
  0 < t -> 0 < h -> (mu setT <= M%:E)%E -> compact K ->
  exists (I : finType) (a : I -> X) (r w : I -> R) (A : I -> set X),
    cz_cells a r w A.
Proof.
move=> mp mm meas tp hp mass ck.
have [I [a [r [cen balls dis cov]]]] := cz_stopping_cover mp mm tp hp mass ck.
have bk := closed_borel_set (compact_closed (@metric_hausdorff R X) ck).
have bf i : borel_set (B (a i) (5*r i)) :=
  closed_borel_set (@metric_closed_ball_closed R X _ _).
have [A [ba sub uniq part]] := cz_stopping_partition bk bf cov.
pose w i := fine (mu (A i)).
have wi i : mu (A i) = (w i)%:E /\ 0 <= w i <= t*(8*r i)^+m.
  have [hi up _] := balls i.
  apply: (cz_cell_mass mm); apply: (le_trans _ up).
  apply: (measure_mono mm); apply: (subset_trans (sub i))=> x hx.
  apply: (le_trans hx).
  apply: (ler_wpM2r (ltW (lt_le_trans hp hi))).
  by rewrite ler_nat.
have eqw i := (wi i).1.
exists I, a, r, w, A; constructor=> //.
- by move=> i; exact: (wi i).2.
exact: (cz_cell_mass_sum mm (fun i => meas _ (ba i)) uniq part eqw).
Qed.

End StoppingCells.
