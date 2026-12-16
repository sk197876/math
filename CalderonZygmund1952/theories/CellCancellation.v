(** Calderón–Zygmund (1952), Chapter I. Cancellation of the
    two contributions with the same cell masses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From CalderonZygmund1952 Require Import StoppingRadii StoppingCells CellIntegrals
  GoodDensity WeightedCancellation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CellCancellation.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Variables (mu vol : set X -> \bar R) (K : set X) (t h D : R).
Variables (I : finType) (a : I -> X) (r w : I -> R) (A : I -> set X).
Local Notation Q i := (B (a i) (r i)).
Local Notation v i := (D*(r i)^+m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation laws := (@CharacteristicFunction.laws R X).
Local Notation c := (cz_average m D r w).
Local Notation f := (cz_good_density D a r w).
Hypotheses (hp : 0 < h) (dp : 0 < D) (cells : cz_cells mu K t h a r w A).

(** Source for [cz_cell_indicator]: blueprint eq:split:g.
    The assigned cells give a partition also at the boundary
    of each of the closed balls. *)
Lemma cz_cell_indicator y : chi K y = \sum_i chi (A i) y.
Proof.
case: (pselect (K y))=> ky.
- rewrite (characteristic_on_set (laws _) ky).
  rewrite -(cz_partition cells) in ky; have [i _ iy] := ky.
  rewrite (bigD1 i) //= (characteristic_on_set (laws _) iy).
  rewrite big1 ?addr0 // => j /eqP ne.
  apply: (characteristic_off_set (laws _))=> jy.
  by apply: ne; exact: (cz_unique cells jy iy).
rewrite (characteristic_off_set (laws _) ky).
rewrite big1 // => i _; apply: (characteristic_off_set (laws _))=> iy.
by apply: ky; rewrite -(cz_partition cells); exists i.
Qed.

Hypotheses (mm : is_measure mu) (mv : is_measure vol)
  (ma : forall i, measure_measurable mu (A i))
  (meas : forall i, measure_measurable vol (Q i))
  (volume : forall i, vol (Q i) = (v i)%:E).

(** Source for [cz_cell_cancellation]: blueprint lem:cancel,
    eq:cancel:pointwise and eq:weak:bad. The original mass and
    its replacement both integrate the centre value to the same
    number. The oscillation on the fivefold ball controls both
    errors, giving the factor two. *)
Theorem cz_cell_cancellation (k : X -> R) (e : I -> R) (u b : R) :
  is_measure_integral mu (real_total_integrand (fun y => k y * chi K y)) u%:E ->
  int (fun y => k y * f y) b ->
  (forall i y, B (a i) (5*r i) y -> `|k y - k (a i)| <= e i) ->
  `|u-b| <= 2*(\sum_i e i*w i).
Proof.
move=> ki gi osc.
pose z i := k (a i).
pose P i := chi (A i).
pose G i y := c i * chi (Q i) y.
have pi i : is_measure_integral mu (real_total_integrand (P i)) (w i)%:E.
  rewrite -(cz_weight cells i).
  exact (@measure_characteristic_integral R X mu mm _ _ (laws _) (ma i)).
have vi i : int (G i) (w i) := cz_average_integral hp dp cells mv meas volume i.
have pn i y : 0 <= P i y.
  rewrite /P; case: (pselect (A i y))=> ay.
  - by rewrite (characteristic_on_set (laws _) ay).
  by rewrite (characteristic_off_set (laws _) ay).
have gn i y : 0 <= G i y.
  rewrite /G; case: (pselect (Q i y))=> qy.
  - rewrite (characteristic_on_set (laws _) qy) mulr1.
    exact: (andP (cz_average_bound hp dp cells i).2).1.
  by rewrite (characteristic_off_set (laws _) qy) mulr0.
have ep i y : P i y != 0 -> `|k y-z i| <= e i.
  move=> ne; apply: osc; apply: (cz_inside cells); case: (pselect (A i y))=> // off.
  by move: ne; rewrite /P (characteristic_off_set (laws _) off) eqxx.
have eg i y : G i y != 0 -> `|k y-z i| <= e i.
  move=> ne; apply: osc; case: (pselect (Q i y))=> qy.
  - have [lo _ _] := cz_radius cells i.
    apply: (le_trans qy); by rewrite ler_peMl ?ler1n //; exact (le_trans (ltW hp) lo).
  by move: ne; rewrite /G (characteristic_off_set (laws _) qy) mulr0 eqxx.
have eq : (fun y => k y * chi K y) = (fun y => k y * (\sum_i P i y)).
  by apply: funext=> y; rewrite cz_cell_indicator.
rewrite eq in ki.
have l := cz_weighted_cancellation mm pi pn ep ki.
have r' := cz_weighted_cancellation mv vi gn eg gi.
have twice (x : R) : 2*x=x+x by ring.
rewrite -(subrK (\sum_i z i*w i) u) -addrA twice.
apply: (le_trans (ler_normD _ _)).
by apply: lerD l _; rewrite distrC.
Qed.

End CellCancellation.
