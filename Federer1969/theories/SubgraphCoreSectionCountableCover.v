(** Federer (1969), 4.5.9 (14), p. 493. Pass from local equality
    of the two variation measures to equality on all ambient sets. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureDisjointIntersectionSum
  NonnegativeSumSupport TopologicalBorel SetSequenceDisjointification.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [subgraph_core_section_countable_cover]: the local
    applications of 4.3.8 in Federer 4.5.9 (14), p. 493, determine
    the original whole ambient variation, by 2.1.3(3), p. 55. *)
Lemma subgraph_core_section_countable_cover (R : realType) (X : topologicalType)
    (mu nu : set X -> \bar R) (W : nat -> set X) :
  is_measure mu -> is_measure nu ->
  (forall A, borel_set A -> measure_measurable mu A) ->
  (forall A, borel_set A -> measure_measurable nu A) ->
  (forall i, open (W i)) -> (\bigcup_i W i) = setT ->
  (forall i A, A `<=` W i -> mu A = nu A) -> mu = nu.
Proof.
move=> hm hn hMu hNu hW hCover hSame.
pose P := set_sequence_disjointify W.
have hPB i : borel_set (P i).
  apply: borel_set_difference (open_borel_set (hW i)) _.
  apply: borel_set_countable_union; first exact: countableP.
  by move=> j _; exact: open_borel_set (hW j).
have hPD i j : i != j -> forall x, P i x -> P j x -> False.
  exact: (@set_sequence_disjointify_disjoint X W i j).
have eP : (\bigcup_i P i) = setT by rewrite set_sequence_disjointify_union.
apply: funext => A.
have eMu := @measure_disjoint_union_intersection_sum R X mu P hm
  (fun i => hMu _ (hPB i)) hPD A.
have eNu := @measure_disjoint_union_intersection_sum R X nu P hn
  (fun i => hNu _ (hPB i)) hPD A.
rewrite eP setTI in eMu eNu.
rewrite eMu eNu; apply: nonnegative_sum_ext => i _.
have hSub : P i `&` A `<=` W i by move=> x [[hx _] _].
exact: (@hSame i (P i `&` A) hSub).
Qed.
