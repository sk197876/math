(** Giusti (2003), Theorem 2.10, p. 54.
    The half-open representatives are Lebesgue measurable and their
    volumes have the original ratio of two to the ambient dimension. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureSplit LebesgueScalarMeasure
  EuclideanLebesgueHaar EuclideanLebesgueDimensions EuclideanLebesgueBoxes.
From Giusti2003 Require Import CalderonZygmundCubes.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CellVolumes.
Variable R : realType.
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (@lebesgue_scalar_is_measure R).

Lemma giusti_2_10_half_open_interval (a b : R) :
  a <= b -> measure_measurable L1 [set t | a <= t < b] /\
    L1 [set t | a <= t < b] = (b-a)%:E.
Proof.
move=> hab; split.
- have e : [set t | a <= t < b] = `[a,b] `\` [set b].
    apply/seteqP; split=> t /=; rewrite in_itv /=.
    + move=> /andP [hl hu]; split; first by rewrite hl ltW.
      by move=> he; move: hu; rewrite he ltxx.
    move=> [/andP [hl hu] hb]; apply/andP; split=> //.
    rewrite lt_neqAle hu andbT.
    by apply/negP=> /eqP he; apply: hb.
  rewrite e; apply: (measure_measurable_difference hL1 (lebesgue_scalar_segment_measurable a b)).
  exact: (measure_null_measurable hL1 (lebesgue_scalar_singleton b)).
apply/eqP; rewrite eq_le; apply/andP; split.
- rewrite -lebesgue_scalar_segment //.
  apply: (measure_mono hL1)=> t /= /andP [hl hu].
  by rewrite in_itv /= hl ltW.
rewrite -lebesgue_scalar_open_interval //.
apply: (measure_mono hL1)=> t /=; rewrite in_itv /= => /andP [hl hu].
by rewrite ltW.
Qed.

Variable n : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation I := {ffun 'I_n -> nat}.
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variable corner : R_n R n.
Variable side : R.
Hypothesis hSide : 0 < side.
Local Notation w := (giusti_calderon_zygmund_side side).
Local Notation C := (giusti_calderon_zygmund_cube corner side).

Lemma giusti_2_10_cell_volume k (j : I) :
  (forall i, (j i < 2^k)%N) ->
  measure_measurable Leb (C k j) /\ Leb (C k j) = ((w k)^+n)%:E.
Proof.
move=> hj.
pose lo i := corner i+(j i)%:R*w k.
pose hi i := corner i+(j i).+1%:R*w k.
have hDiff i : hi i - lo i = w k.
  rewrite /hi /lo -[in ((j i).+1%:R : R)]addn1 natrD mulrDl mul1r.
  lra.
have hW := giusti_calderon_zygmund_side_positive hSide k.
have hLH i : lo i <= hi i by rewrite -subr_ge0 hDiff ltW.
pose A i := [set t : R | lo i <= t < hi i].
have hA i := giusti_2_10_half_open_interval (hLH i).
have hBox := @euclidean_coordinate_box_measure R n A (fun i => (hA i).1).
have -> : C k j = euclidean_coordinate_box A.
  apply/seteqP; split=> x; first by move=> [_ h].
  by move=> h; split.
have e i : L1 (A i) = (w k)%:E by rewrite (hA i).2 hDiff.
split; first exact hBox.1.
rewrite hBox.2.
transitivity (\prod_(i<n) (w k)%:E)%E; first by apply: eq_bigr=> i _; exact: e.
by rewrite prodEFin prodr_const card_ord.
Qed.

Lemma giusti_2_10_invalid_cell_empty k (j : I) :
  ~ (forall i, (j i < 2^k)%N) -> C k j = set0.
Proof. by move=> hJ; apply/seteqP; split=> x // -[h _]; exact: hJ h. Qed.

Lemma giusti_2_10_cell_measurable k (j : I) : measure_measurable Leb (C k j).
Proof.
case: (pselect (forall i, (j i < 2^k)%N))=> hJ.
- exact: (giusti_2_10_cell_volume hJ).1.
rewrite (giusti_2_10_invalid_cell_empty hJ).
exact: measure_measurable_empty hLeb.
Qed.

Lemma giusti_2_10_child_volume k (j : I) :
  (forall i, (j i < 2^k.+1)%N) ->
  Leb (C k (giusti_calderon_zygmund_parent k j)) = (((2:R)^+n)%:E * Leb (C k.+1 j))%E.
Proof.
move=> hJ.
have hP i : (giusti_calderon_zygmund_parent k j i < 2^k)%N.
  by rewrite /giusti_calderon_zygmund_parent ffunE ltn_divLR // -expnSr; exact: hJ.
rewrite (giusti_2_10_cell_volume hP).2 (giusti_2_10_cell_volume hJ).2 -EFinM.
by rewrite giusti_calderon_zygmund_side_step exprMn.
Qed.
End CellVolumes.
