(** OpenAI (2026), Lemma 6.3. Geometric intervals of densities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PackingBins.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

Variable R : realType.
Local Notation measure := (set X -> \bar R).
Local Open Scope ereal_scope.

(** Source for [aer_packing_bin]: blueprint pk:new-retrace.
    The number N of geometric intervals is any integer
    large enough to contain the band. *)
Lemma aer_packing_bin (a e y : R) (N : nat) :
    (a <= y < a* e^+N)%R ->
    exists i, (i < N)%N /\ (a* e^+i <= y <= e*(a* e^+i))%R.
Proof.
elim: N=> [|N ih] /andP[lo hi].
- by rewrite expr0 mulr1 ltNge lo in hi.
case: (ltP y (a* e^+N)%R)=> split0.
- have [i [ik level]] := ih (introT andP (conj lo split0)).
  by exists i; split=> //; exact (leq_trans ik (leqnSn N)).
exists N; split; first exact (ltnSn _).
by rewrite split0 /=; rewrite exprS mulrCA in hi; exact (ltW hi).
Qed.

(** Source for [aer_packing_bin_mass]: blueprint
    pk:new-retrace. Sum the losses on the N classes
    of high stopping cubes. The classes may overlap. *)
Lemma aer_packing_bin_mass (mu : measure) (F : nat -> set X) (v : R) (N : nat) :
    is_measure mu -> (0 <= v)%R ->
    (forall i, mu (F i) <= v%:E * mu setT) ->
    mu (\bigcup_(i in [set i : nat | (i < N)%N]) F i)
      <= (N%:R* v)%:E * mu setT.
Proof.
move=> mm vn bound.
pose U n := \bigcup_(i in [set i : nat | (i < n)%N]) F i.
elim: N=> [|n ih].
- have empty : U 0%N = set0.
    apply/seteqP; split=> [x [i hi _]|x []].
    by [].
  by rewrite -/(U 0%N) empty measure_empty // mul0r mul0e.
have sub : U n.+1 `<=` U n `|` F n.
  move=> x [i hi hx].
  change (is_true (i < n.+1)%N) in hi.
  rewrite ltnS leq_eqVlt in hi; move/orP: hi=> [/eqP eqn|lt].
  - by right; rewrite -eqn.
  by left; exists i.
apply: le_trans (measure_binary_cover mm sub) _.
apply: le_trans (leeD ih (bound n)) _.
have nn := mulr_ge0 (ler0n R n) vn.
by rewrite -addn1 natrD mulrDl mul1r EFinD ge0_muleDl ?lee_fin ?measure_nonnegative.
Qed.
End PackingBins.
