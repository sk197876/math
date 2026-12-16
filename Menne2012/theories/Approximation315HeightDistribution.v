(** Menne (2010), proof of Lemma 3.15(6), pp. 397–398, and
    Menne (2012), proof of Lemma 5.7(8), p. 34. For a strict
    superlevel, discard the indices whose height bounds are at
    most the level. Compare the remaining enlarged-ball masses
    with the sum of the disjoint base-ball masses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal.
From Federer Require Import MeasureUP MeasureBasic MeasureIndexedCover MeasureCountableAdditivity
  NonnegativeSum NonnegativeSumScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightDistribution.
Variables (R : realType) (X Y J : choiceType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (measure_mu : is_measure mu) (measure_nu : is_measure nu).
Variables (I : set J) (E : J -> set X) (F : J -> set Y).
Variables (d : X -> R) (g : Y -> R) (h : J -> R) (scale gain : R).

Theorem menne_3_15_height_distribution :
  countable I -> 0 <= scale ->
  (forall i, I i -> measure_measurable nu (F i)) ->
  (forall i j, I i -> I j -> i != j -> forall y, F i y -> F j y -> False) ->
  (forall i, I i -> (mu (E i) <= scale%:E * nu (F i))%E) ->
  (forall i x, I i -> E i x -> d x <= h i) ->
  (forall i y, I i -> F i y -> h i <= gain*g y) ->
  forall gamma : R,
  (mu ((\bigcup_(i in I) E i) `&` [set x | (gamma < d x)%R]) <=
    scale%:E * nu [set y | (gamma < gain*g y)%R])%E.
Proof.
move=> count_I scale0 meas_F disjoint mass height lower gamma.
pose index := [set i | I i /\ gamma < h i].
have included : index `<=` I by move=> i [].
have count_index := sub_countable (subset_card_le included) count_I.
have hcover :
    ((\bigcup_(i in I) E i) `&` [set x | gamma < d x]) `<=` \bigcup_(i in index) E i.
  move=> x [[i Ii Ei] hx].
  exists i; last exact: Ei.
  by split=> //; exact: lt_le_trans hx (@height i x Ii Ei).
apply: le_trans (@measure_indexed_cover R X J mu measure_mu _ index E count_index hcover) _.
have summand :
    (nonnegative_sum index (fun i => mu (E i)) <=
      nonnegative_sum index (fun i => scale%:E * nu (F i)))%E.
  by apply: nonnegative_sum_mono=> i hi; exact: mass i hi.1.
apply: le_trans summand _.
have compare := @nonnegative_sum_scale R J index (fun i => nu (F i)) scale scale0
  (fun i _ => measure_nonnegative measure_nu _).
have exact_sum := @measure_countable_disjoint_additivity R Y J nu measure_nu index F count_index
  (fun i hi => meas_F i hi.1) (fun i j hi hj => disjoint i j hi.1 hj.1).
rewrite compare -exact_sum.
apply: lee_wpmul2l; first by rewrite lee_fin.
apply: (@measure_mono R Y nu measure_nu)=> y [i hi hy].
exact: lt_le_trans hi.2 (lower i y hi.1 hy).
Qed.

End HeightDistribution.
