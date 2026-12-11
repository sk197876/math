(** Giusti (2003), Lemma 2.3, (2.33) and (2.36), pp. 59–60.
    The superlevel of the original field is covered by the superlevels
    of the fields recentered at the mean of each stopped cube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology lra.
From Federer Require Import RealNormUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureAlmostSubsetBound MeasureIndexedCover NonnegativeSum.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StoppedLevels.
Variables (R : realType) (X I : choiceType) (W : lmodType R).
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable domain : set X.
Variable cube : I -> set X.
Variable selected : set I.
Hypothesis hCount : countable selected.
Variable u : X -> W.
Variable avg : I -> W.
Variables (sigma delta : R).

Definition giusti_jn_level (x : X) := domain x /\ sigma < N (u x).
Definition giusti_jn_child_level (i : I) (x : X) :=
  cube i x /\ sigma-delta < N (u x-avg i).

Lemma giusti_2_3_shifted_child_level (i : I) (x : X) :
  cube i x -> N (avg i) <= delta -> sigma < N (u x) ->
  giusti_jn_child_level i x.
Proof.
move=> hx hMean hLevel; split=> //.
have hTriangle : N (u x) <= N (u x-avg i)+N (avg i).
  have h := real_seminorm_triangle hN.1 (u x-avg i) (avg i).
  by rewrite subrK in h.
have h := lt_le_trans hLevel hTriangle.
lra.
Qed.

Theorem giusti_2_3_stopped_superlevel_cover :
  (forall i, selected i -> N (avg i) <= delta) ->
  measure_almost_everywhere mu
    [set x | domain x -> ~ (\bigcup_(i in selected) cube i) x -> N (u x) <= sigma] ->
  (mu giusti_jn_level <=
    nonnegative_sum selected (fun i => mu (giusti_jn_child_level i)))%E.
Proof.
move=> hMean hOutside.
pose Wset := \bigcup_(i in selected) giusti_jn_child_level i.
have hCover : measure_almost_everywhere mu [set x | giusti_jn_level x -> Wset x].
  apply: (measure_almost_everywhere_mono hMu _ hOutside)=> x hx [hD hL].
  case: (pselect ((\bigcup_(i in selected) cube i) x))=> [[i hi hCube]|hNcube].
  - exists i=> //; exact: giusti_2_3_shifted_child_level hCube (hMean i hi) hL.
  exfalso; have h := lt_le_trans hL (hx hD hNcube).
  by move: h; rewrite ltxx.
apply: le_trans (@measure_almost_subset_bound R X mu hMu _ _ hCover) _.
exact: (@measure_indexed_cover R X I mu hMu Wset selected _ hCount (fun _ hx => hx)).
Qed.
End StoppedLevels.
