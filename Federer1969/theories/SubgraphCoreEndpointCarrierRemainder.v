(** Federer (1969), 4.5.9(5), pp. 491–493. After the density
    comparison for the two endpoint graphs, the null exceptions
    leave the same original full Hausdorff restriction to C. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostBasic MeasureNullModification.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [subgraph_core_endpoint_carrier_remainder]: the
    null-set inclusions in the opening of the proof of (5), p. 491.
    The endpoint set D is covered by the positive content-density
    set L up to a null set. The estimate on p. 493 puts L in M. *)
Lemma subgraph_core_endpoint_carrier_remainder (R : realType)
    (X : choiceType) (H : set X -> \bar R) (B C D L M J : set X) :
  is_measure H -> B `<=` C -> (C `\` (D `|` B)) `<=` J -> H J = 0%E ->
  H (D `\` L) = 0%E -> L `<=` M -> H (M `\` B) = 0%E ->
  H (C `\` B) = 0%E /\ measure_restrict H B = measure_restrict H C.
Proof.
move=> hm hBC hJ hNull hD hLM hM.
have hCover : (C `\` B) `<=` (J `|` (D `\` L)) `|` (M `\` B).
  move=> x [hx hNot].
  case: (pselect (D x)) => hDx; last by left; left; apply: hJ; split=> //; case.
  case: (pselect (L x)) => hLx; first by right; split; [exact: hLM _ hLx|].
  by left; right; split.
have hCB := measure_null_subset hm hCover
  (measure_null_union hm (measure_null_union hm hNull hD) hM).
split; first exact hCB.
apply: funext=> U; rewrite /measure_restrict.
apply: (@measure_null_modification_value R X H hm _ _ (C `\` B) hCB).
move=> x hx; split.
- by move=> [hX hU]; split; [exact: hBC x hX|].
move=> [hX hU]; split; last exact hU.
apply: contrapT=> h; exact: hx (conj hX h).
Qed.
