(** OpenAI (2026), Section 5.4. The split in the enlarged list. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessMaximum.

From OpenAI2026aer Require Import ExcessCrossing.

From OpenAI2026aer Require Import ExcessSplitList.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessListSplit.
Variables (R : realType) (X : metricType R) (q : nat)
  (small large : 'I_q -> X) (W : seq X) (d g r S : R).
Local Notation tol := (d+g).
Local Notation label := (exists L : 'I_q -> bool,
  (forall c, exists i, L i = c) /\
  forall i j, L i != L j -> 10*r <= mdist (large i) (large j)).

(** Source for [aer_excess_list_split]: blueprint eq:ex:transition.
    The representatives of two different wells stay far
    apart after passing to the enlarged ball. *)
Theorem aer_excess_list_split :
    0 <= r -> 2*(q%:R*(10*r))+2*tol < S ->
    uniq W -> (1 < size W)%N ->
    (forall x y, x \in W -> y \in W -> x != y -> S <= mdist x y) ->
    (forall x, x \in W -> exists i, mdist x (small i) <= d) ->
    (forall i, exists j, mdist (small i) (large j) <= g) ->
    label.
Proof.
move=> rn wide uq many gap rep close.
have two : exists x y, [ /\ x \in W, y \in W & x != y ].
  case: W uq many=> [|x [|y V]] //= /andP[neq _] _.
  rewrite in_cons negb_or in neq.
  by exists x,y; rewrite mem_head in_cons mem_head orbT; split=> //;
    exact (andP neq).1.
have [x [y [wx wy neq]]] := two.
have xy := gap _ _ wx wy neq.
have entry z (wz : z \in W) : exists i, mdist z (large i) <= tol.
  have [i first] := rep _ wz.
  have [j second] := close i.
  by exists j; exact (le_trans (metric_triangle _ _ _) (lerD first second)).
have [i xi] := entry x wx; have [j yj] := entry y wy.
apply: (@aer_excess_split_diameter R X q large i (10*r) i j
  (mulr_ge0 (ler0n R 10) rn)).
have first := metric_triangle x (large i) y.
have second := metric_triangle (large i) (large j) y.
by rewrite (metric_sym (large j) y) in second; lra.
Qed.

(** Source for [aer_excess_list_coverage]: blueprint eq:ex:rough-height
    and eq:ex:transition. The same enlarged list is used
    for the support and for the far region. *)
Theorem aer_excess_list_coverage :
    (forall i, exists j, mdist (large i) (small j) <= g) ->
    (forall j, exists w, w \in W /\ mdist w (small j) <= d) ->
    forall i, exists w, w \in W /\ mdist (large i) w <= tol.
Proof.
move=> next covered i.
have [j cost] := next i.
have [w [ww close]] := covered j.
exists w; split=> //.
rewrite addrC; rewrite metric_sym in close.
exact (le_trans (metric_triangle _ _ _) (lerD cost close)).
Qed.

(** Source for [aer_excess_list_neighbour]: blueprint
    eq:ex:multiplier-bounds. A neighbourhood of the list
    is contained in the corresponding union of balls
    about the wells. *)
Theorem aer_excess_list_neighbour :
    (forall i, exists w, w \in W /\ mdist (large i) w <= d) ->
    forall z, (exists i, mdist z (large i) <= r) ->
    exists w, w \in W /\ mdist z w <= r+d.
Proof.
move=> represented z [i first].
have [w [ww second]] := represented i.
by exists w; split=> //; exact (le_trans (metric_triangle _ _ _) (lerD first second)).
Qed.
End ExcessListSplit.
