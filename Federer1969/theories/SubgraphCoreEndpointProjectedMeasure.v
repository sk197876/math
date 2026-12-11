(** Federer (1969), 4.5.9(5), p. 492. Removing the null vertical
    jump cylinder and using injectivity off E identifies the
    projected restricted horizontal variation as L^n restricted
    to the actual endpoint projection P. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasurePushforward MeasureAlmostBasic MeasureNullModification.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [subgraph_core_endpoint_projected_measure]: the
    two original null modifications of Federer 4.5.9(5), p. 492.
    The fibre identity is needed only on the current carrier and
    away from the inverse image of the base jump set. *)
Lemma subgraph_core_endpoint_projected_measure (R : realType)
    (X Y : choiceType) (mu : set X -> \bar R) (p : X -> Y)
    (C W : set X) (E P : set Y) :
  is_measure mu -> mu (~` C) = 0%E -> mu (p @^-1` E) = 0%E ->
  ((C `&` W) `\` (p @^-1` E)) =
    ((C `&` (p @^-1` P)) `\` (p @^-1` E)) ->
  measure_pushforward p (measure_restrict mu W) =
    measure_restrict (measure_pushforward p mu) P.
Proof.
move=> hm hC hE hSets.
pose N := (~` C) `|` (p @^-1` E).
have hN : mu N = 0%E := measure_null_union hm hC hE.
have hAgree x : ~ N x -> (W x <-> P (p x)).
  move=> hx.
  have hCx : C x by apply: contrapT=> h; exact: hx (or_introl h).
  have hEx : ~ (p @^-1` E) x := fun h => hx (or_intror h).
  split.
  - move=> hW; have hw : ((C `&` W) `\` (p @^-1` E)) x by split=> //; split.
    by rewrite hSets in hw; exact hw.1.2.
  move=> hP.
  have hp : ((C `&` (p @^-1` P)) `\` (p @^-1` E)) x by split=> //; split.
  by rewrite -hSets in hp; exact hp.1.2.
apply: funext=> S; rewrite /measure_pushforward /measure_restrict preimage_setI.
apply: (@measure_null_modification_value R X mu hm _ _ N hN).
move=> x hx; split.
- by move=> [hW hS]; split; [exact: (hAgree x hx).1 hW|].
by move=> [hP hS]; split; [exact: (hAgree x hx).2 hP|].
Qed.
