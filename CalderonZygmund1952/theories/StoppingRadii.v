(** Calderón–Zygmund (1952), Chapter I, Lemma 1, pp. 91–92.
    Stopping radii for a finite measure at a fixed lower scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StoppingRadii.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Variable mu : set X -> \bar R.
Variables (t h : R).

(** Source for [cz_stopping_ball]: blueprint lem:cz1 and
    lem:split, eq:split:mean. Use closed balls with radii
    at least the scale h of the regularisation. *)
Definition cz_stopping_ball (x : X) (r : R) :=
  [ /\ h <= r, (mu (B x (8*r)) <= (t*(8*r)^+m)%:E)%E &
    r = h \/ ((t*r^+m)%:E < mu (B x r))%E ].

Hypotheses (mp : (0 < m)%N) (mm : is_measure mu) (tp : 0 < t) (hp : 0 < h).
Variables M : R.
Hypothesis mass : (mu setT <= M%:E)%E.
Local Notation Rj j := ((8:R)^+j*h).

(** Source for [cz_stopping_descent]: blueprint lem:cz1,
    eq:cz1:mesh. Decrease the radius by a factor of eight
    until the mass exceeds the threshold or the last scale
    is reached. *)
Lemma cz_stopping_descent (x : X) (j : nat) :
  (mu (B x (8*Rj j)) <= (t*(8*Rj j)^+m)%:E)%E ->
  exists r, r <= Rj j /\ cz_stopping_ball x r.
Proof.
elim: j=> [|j ih].
- rewrite expr0 mul1r=> top; exists h; split=> //.
  by split=> //; left.
rewrite exprS -mulrA=> top.
case: (leP (mu (B x (8*Rj j))) ((t*(8*Rj j)^+m)%:E))=> [low|high].
- have [r [le ok]] := ih low.
  exists r; split=> //.
  apply: (le_trans le).
  by rewrite ler_peMl ?mulr_ge0 ?exprn_ge0 ?ler0n ?ler1n ?ltW.
exists (8*Rj j); split=> //; split=> //; last by right.
rewrite mulrA -exprS.
apply: ler_peMl (ltW hp) _.
by rewrite exprn_ege1 // ler1n.
Qed.

(** Source for [cz_stopping_radii]: blueprint lem:cz1,
    before eq:cz1:mesh. The initial scale works at every
    centre, irrespective of how much of the support lies
    in the ball. *)
Theorem cz_stopping_radii :
  exists L, forall x, exists r, r <= L /\ cz_stopping_ball x r.
Proof.
have eight : (1:R) < 8 by rewrite ltr1n.
have [j large] := @geometric_powers_unbounded R 8 (Num.max 1 (M/t)/h) eight.
have big : Num.max 1 (M/t) <= Rj j by rewrite -ler_pdivrMr // ltW.
have base : 1 <= Rj j by apply: le_trans big; rewrite le_max lexx.
have bound : M/t <= Rj j by apply: le_trans big; rewrite le_max lexx orbT.
have rp := lt_le_trans ltr01 base.
have lift := ler_peMl (ltW rp) (ltW eight).
have top := @ler_weXn2l R (8*Rj j) (le_trans base lift) 1 m mp.
rewrite expr1 in top.
have le : M <= t*(8*Rj j)^+m.
  by rewrite mulrC -ler_pdivrMr //; exact (le_trans bound (le_trans lift top)).
exists (Rj j)=> x; apply: cz_stopping_descent.
apply: (le_trans (measure_mono mm (@subsetT X _))).
by apply: (le_trans mass); rewrite lee_fin.
Qed.
End StoppingRadii.
