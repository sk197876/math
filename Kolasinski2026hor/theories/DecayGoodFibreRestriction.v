(** Kolasiński, Lemma 9.19. Restrict the canonical active
    fibres to the test ball and keep their barycentre
    derivative on the good base of that ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology cardinality.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm Hom NormDifferentialUP LipschitzUP MeasureUP MeasureAlmostUP MeasureAlmostBasic CountingMeasure.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From Menne2012 Require Import MultiplePointAverage.
From MK2 Require Import DecayGoodFibreGradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGoodFibreRestriction.
Variables (R : realType) (n k Q : nat) (J : countType).
Local Notation m := n.+1.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (Hom (E m) (E k)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation M := (menne_multiple_point_space (X k) Q).
Variables (U X0 : set (X m)) (B D : J -> set (X m)) (u : J -> X m -> X k) (Du : J -> X m -> H).
Variables (f : X m -> M) (g : X m -> X k) (Dg : X m -> H).
Local Notation q := (Q%:R : R).

Theorem mk2_9_19_restricted_good_base_gradient :
  (0 < Q)%N -> measure_measurable Leb X0 -> (forall j, measure_measurable Leb (B j)) ->
  (forall j, is_metric_lipschitz setT (u j)) ->
  (forall x y, X0 x -> @counting_measure R J [set j | B j x /\ u j x=y] =
    (menne_multiplicity (f x) y)%:R%:E) ->
  (forall j, D j `<=` B j /\ Leb (B j `\` D j)=0%E) ->
  (forall j x, D j x -> has_norm_differential (N m) (N k) setT (u j) x (Du j x)) ->
  (forall x, X0 x -> g x=menne_multiple_point_average (f x)) ->
  measure_almost_everywhere Leb [set x | has_norm_differential (N m) (N k) setT g x (Dg x)] ->
  measure_almost_everywhere_on Leb (U `&` X0) [set x |
    exists e : 'I_Q -> J, injective e /\ [set j | (U `&` D j) x]=e @` setT /\ Dg x=q^-1 *: (\sum_i Du (e i) x)].
Proof.
move=> Q0 measured_X0 measured_B lips counts domains full_Du agrees Dg_actual.
have LM := euclidean_lebesgue_is_measure R m.
have on_X0 : measure_almost_everywhere_on Leb X0 [set x | has_norm_differential (N m) (N k) setT g x (Dg x)].
  apply/(measure_almost_everywhere_on_implication Leb X0).
  by apply: (measure_almost_everywhere_mono LM _ Dg_actual)=> x dx _.
have whole := @mk2_9_19_good_base_gradient R n k Q J X0 B D u Du f g Dg Q0 measured_X0 measured_B
  lips counts domains full_Du agrees on_X0.
apply/(measure_almost_everywhere_on_implication Leb (U `&` X0)).
apply: (measure_almost_everywhere_mono LM _ ((measure_almost_everywhere_on_implication _ _ _).1 whole))=> x hx [Ux Xx].
have [e [inj [active average]]] := hx Xx.
exists e; split=> //; split; last exact average.
rewrite -active; apply/seteqP; by split=> j; [move=> [_ Dx]|move=> Dx; split].
Qed.

End DecayGoodFibreRestriction.
