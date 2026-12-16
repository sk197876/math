(** Kolasiński, Lemma 9.15. The differentiability domains
    retain all active sheets away from the union of their
    exceptional sets. The active index set has cardinality Q. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  CountingMeasure CountingFinitePredicate NonnegativeSum NonnegativeSumProduct.
From Menne2010 Require Import MultiplePoints MatchingMetric ActiveSheetCount.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetCount.
Variables (R : realType) (k l Q : nat) (I : countType).
Local Notation X d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Local Notation count := (@counting_measure R I).
Variables (A : set (X k)) (f : X k -> MP).
Variables (B D : I -> set (X k)) (u : I -> X k -> X l).
Local Notation active x := ([set i | B i x]).
Local Notation differentiable x := ([set i | D i x]).

Theorem mk2_9_15_sheet_count_almost_everywhere :
  (forall x y, A x -> count [set i | B i x /\ u i x = y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall i, D i `<=` B i /\ L (B i `\` D i) = 0%E) ->
  measure_almost_everywhere_on L A
    [set x | differentiable x = active x /\ count (differentiable x) = Q%:R%:E].
Proof.
move=> counts domains.
have measure_L := @euclidean_lebesgue_is_measure R k.
pose exceptional := \bigcup_i (B i `\` D i).
have null : L exceptional = 0%E.
  exact: (@measure_null_countable_union R (X k) I L measure_L setT (fun i => B i `\` D i)
    (countableP _) (fun i _ => (domains i).2)).
apply: (@measure_null_subset R (X k) L measure_L _ exceptional _ null).
move=> x [Ax bad].
case: (pselect (exceptional x))=> [inside|outside]; first exact inside.
exfalso; apply: bad.
have same : differentiable x = active x.
  apply/seteqP; split=> i; first exact: (domains i).1 x.
  move=> Bx; case: (pselect (D i x))=> [Dx|not_D]; first exact Dx.
  exfalso; apply: outside; by exists i.
have [e [inj_e [image _]]] := @menne_active_sheet_count R (X l) I Q (active x) (fun i => u i x)
  (f x) (fun y => counts x y Ax).
have count_image : count (e @` setT) = Q%:R%:E.
  rewrite counting_measure_sum nonnegative_sum_injective_image; last first.
  - by move=> i _; rewrite lee_fin ler01.
  - by move=> i j _ _; exact: inj_e.
  by rewrite -counting_measure_sum counting_finite_whole card_ord.
split; first exact same.
by rewrite same image count_image.
Qed.

End DecaySheetCount.
