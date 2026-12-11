(** Federer (1969), 4.5.6, p. 479. Once a compact characteristic
    limit has been identified with the halfspace locally, the
    symmetric-difference mass bounds both phase errors. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureNullModification.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [gauss_green_phase_error_comparison]: the local
    characteristic limit in the blow-up proof of 4.5.6, p. 479,
    has the same two errors as the halfspace almost everywhere. *)
Lemma gauss_green_phase_error_comparison (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (A G N W B : set X) :
  is_measure mu -> B `<=` W ->
  measure_almost_everywhere_on mu W [set x | G x <-> N x] ->
  (mu (((A `\` N) `|` (N `\` A)) `&` B) <=
    mu ((A `\` G) `|` (G `\` A)))%E.
Proof.
move=> hm hB hAlmost.
pose Z := W `&` ~` [set x | G x <-> N x].
have hZ : mu Z = 0%E := hAlmost.
have e : mu (((A `\` N) `|` (N `\` A)) `&` B) =
    mu (((A `\` G) `|` (G `\` A)) `&` B).
  apply: (@measure_null_modification_value R X mu hm _ _ Z hZ)=> x hx.
  have hOn : B x -> (G x <-> N x).
    move=> hxB; apply: contrapT=> hNG; exact: hx (conj (hB _ hxB) hNG).
  split=> [[hX hxB]|[hX hxB]]; split=> //.
  - have hGN := hOn hxB.
    case: hX=> [[hxA hnN]|[hxN hnA]].
    + by left; split=> // hxG; exact: hnN (hGN.1 hxG).
    by right; split; [exact: hGN.2 hxN|].
  have hGN := hOn hxB.
  case: hX=> [[hxA hnG]|[hxG hnA]].
  - by left; split=> // hxN; exact: hnG (hGN.2 hxN).
  by right; split; [exact: hGN.1 hxG|].
have hSub : (((A `\` G) `|` (G `\` A)) `&` B) `<=` ((A `\` G) `|` (G `\` A)).
  by move=> x [hx _].
have h := @measure_mono R X mu hm _ _ hSub.
by rewrite e.
Qed.
