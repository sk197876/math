(** Menne (2012), proof of 5.7(7), p. 31.
    Before coarea one may use a Borel carrier and a
    natural representative of the density. A null
    modification of the ambient weight changes the
    fibre sum only over the projection of the null set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MappingMultiplicity NonnegativeSum NonnegativeSumRestriction NonnegativeSumSupport.
From Menne2012 Require Import NaturalFibreMultiplicity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectFibreNullReplacement.
Variables (R : realType) (X Y : metricType R) (m : nat).
Variables (p : X -> Y) (A B : set X) (g h : X -> nat).
Local Notation HX := (@hausdorff_measure R X m).
Local Notation HY := (@hausdorff_measure R Y m).

Theorem menne_natural_fibre_null_replacement (N : set X) :
  is_metric_lipschitz_bound setT p 1 -> HX N = 0%E ->
  (forall x, ~ N x ->
    (if x \in A then g x else 0%N) = (if x \in B then h x else 0%N)) ->
  measure_almost_everywhere HY [set y |
    @menne_natural_fibre_sum R X Y p A g y =
    @menne_natural_fibre_sum R X Y p B h y].
Proof.
move=> lipschitz_p null_N weights.
have measure_Y := @hausdorff_measure_is_measure R Y m.
have bound := @hausdorff_lipschitz_on_bound R X Y setT p 1 m N lipschitz_p (subsetT N).
have null_image : HY (p @` N) = 0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative measure_Y) andbT.
  by move: bound; rewrite expr1n null_N mule0.
apply: (measure_null_subset measure_Y _ null_image).
move=> y differs.
case: (pselect ((p @` N) y))=> // outside.
exfalso; apply: differs.
pose E := [set x : X | p x = y].
have fibre_A : mapping_fibre p A y = E `&` A.
  by apply/seteqP; split=> x [hA hB]; split.
have fibre_B : mapping_fibre p B y = E `&` B.
  by apply/seteqP; split=> x [hA hB]; split.
change (@menne_natural_fibre_sum R X Y p A g y = @menne_natural_fibre_sum R X Y p B h y).
rewrite /menne_natural_fibre_sum fibre_A fibre_B -!nonnegative_sum_restrict.
apply: nonnegative_sum_ext=> x hE.
have not_N : ~ N x by move=> hx; apply: outside; exists x.
have same_weight := congr1 (fun k : nat => ((k%:R : R)%:E)) (weights x not_N).
by move: same_weight; case: (x \in A); case: (x \in B).
Qed.

End DefectFibreNullReplacement.
