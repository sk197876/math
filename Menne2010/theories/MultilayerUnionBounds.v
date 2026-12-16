(** Menne (2010), proofs of Lemmas 3.6 and 3.11, pp. 382 and 385.
    The bounds for the individual unit balls give bounds on the mass,
    first variation and tilt on any subset of their finite union. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology.
From Federer Require Import MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic
  FiniteCoverMeasureBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerUnionBounds.
Variables (R : realType) (X : metricType R) (F : {fset X}).
Local Notation U := (\bigcup_(x in [set` F]) @metric_open_ball R X x 1).

Lemma menne_multilayer_finite_union_bound (mu : set X -> \bar R) (A : set X) (b : R) (Q : nat) :
  is_measure mu -> 0 <= b -> (#|` F | <= Q)%N -> A `<=` U ->
  (forall x, x \in F -> (mu (@metric_open_ball R X x 1) <= b%:E)%E) ->
  (mu A <= (Q%:R*b)%:E)%E.
Proof.
move=> measure_mu b0 count included bound.
pose B (i : F) := @metric_open_ball R X (val i) 1.
have cover : A `<=` \bigcup_(i : F) B i.
  move=> z Az; have [x Fx close] := included z Az.
  by exists (Sub x Fx : F).
apply: le_trans (@measure_finite_indexed_cover R X F mu measure_mu A B cover) _.
have summed : (\sum_(i : F) mu (B i) <= \sum_(i : F) b%:E)%E.
  by apply: lee_sum=> i _; exact: bound _ (valP i).
apply: le_trans summed _.
rewrite sumEFin sumr_const cardT -cardE -cardfE -(mulr_natl b #|`F|) lee_fin.
have real_count : (#|`F|%:R : R) <= Q%:R by rewrite ler_nat.
exact: (@ler_wpM2r R b b0 _ _ real_count).
Qed.

End MultilayerUnionBounds.
