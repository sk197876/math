(** Menne (2010), proof of Lemma 3.15(7)(b), p. 399.
    Take the sheets of Theorem 2.5(1) and extend each to the
    whole base space so its ordinary derivative can be used
    in the ambient graph chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  LipschitzUP PartialFunctionUP MeasureUP EuclideanLebesgueDimensions CountingMeasure
  KirszbraunExtension KirszbraunExtensionUP.
From Menne2010 Require Import MultiplePoints MatchingMetric LipschitzSheets.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExtendedSheets.
Variables (R : realType) (n m Q : nat).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation M := (menne_multiple_point_space Z Q).
Local Notation I := (nat * nat * nat)%type.
Variables (D : set Y) (f : Y -> M).

(** Source for [menne_3_15_extended_sheets]: Menne (2010),
    3.15(7)(b), p. 399, and Theorem 2.5(1), p. 375.
    The extensions retain the same domains and counting identity. *)
Theorem menne_3_15_extended_sheets (L : R) :
  measure_measurable Leb D -> 0 <= L ->
  (forall x y, D x -> D y -> menne_matching_distance (f x) (f y) <= L * mdist x y) ->
  exists (A : I -> set Y) (u : I -> Y -> Z),
    [ /\ (forall i, measure_measurable Leb (A i)),
      (forall i, is_metric_lipschitz_bound setT (u i) L),
      (forall i x, A i x -> menne_qvalued_graph D f (x,u i x)) &
      forall x z, D x ->
        @counting_measure R _ [set i | A i x /\ u i x = z] =
          (menne_multiplicity (f x) z)%:R%:E ].
Proof.
move=> meas_D L0 lip.
have [h [sheet count]] := @menne_2_5_1 R n m Q D f L meas_D L0 lip.
pose A (i : I) := partial_function_domain (h i).
have total i x : exists z : Z, A i x -> partial_function_graph (h i) x z.
  case: (pselect (A i x))=> [[z hz]|outside].
  - by exists z.
  - by exists 0; move=> Ax; exfalso; exact: outside Ax.
pose F (i : I) := projT1 (choice (total i)).
have value i := projT2 (choice (total i)).
have lip_F i : is_metric_lipschitz_bound (A i) (F i) L.
  split; first exact: L0.
  move=> x y Ax Ay; have [_ bound] := (sheet i).1.
  exact: (@bound x y _ _ (value i x Ax) (value i y Ay)).
pose u (i : I) := @euclidean_lipschitz_extension R n m (A i) (F i) L (lip_F i).
have ext i := @euclidean_lipschitz_extension_specification R n m (A i) (F i) L (lip_F i).
have value_u i x : A i x -> partial_function_graph (h i) x (u i x).
  by move=> Ax; rewrite (@kirszbraun_extension_agreement_law R n m (A i) (F i) (u i) L
    (ext i) x Ax); exact: value.
exists A, u; split.
- by move=> i; exact: (sheet i).2.1.
- by move=> i; exact: kirszbraun_extension_bound_law (ext i).
- by move=> i x Ax; apply: (sheet i).2.2.2; exact: value_u Ax.
- move=> x z Dx; rewrite -(count x z Dx).
  congr (@counting_measure R _ _).
  apply/seteqP; split=> i; first by move=> [Ax <-]; exact: value_u Ax.
  move=> graph; have Ax : A i x by exists z.
  have same := @partial_function_single_valued Y Z (h i) x (u i x) z
    (@value_u i x Ax) graph.
  by split.
Qed.

End ExtendedSheets.
