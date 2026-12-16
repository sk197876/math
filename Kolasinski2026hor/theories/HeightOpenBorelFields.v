(** MK2, Corollary 4.8. The fields in the integrals are used
    on the open varifold domain and extended by zero to the ambient bundle. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages TopologicalBorel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Lemma mk2_height_open_zero_extension_measurable (R : realType) (X Y : topologicalType)
    (mu : set X -> \bar R) (G : set X) (f : X -> Y) (zero : Y) :
  is_measure mu -> (forall B, borel_set B -> measure_measurable mu B) -> open G ->
  (forall x, G x -> f @ x --> f x) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x=>if `[<G x>] then f x else zero)).
Proof.
move=> hmu hB hG hF.
constructor.
- rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hmu.
move=> V hV; rewrite partial_function_total_preimage.
have hOpen : open (G `&` (f @^-1` V)).
  rewrite openE=> x [hx hv].
  apply: filterI.
  - exact: open_nbhs_nbhs (conj hG hx).
  - exact: (hF x hx V (open_nbhs_nbhs (conj hV hv))).
have hM := hB _ (open_borel_set hOpen).
pose q x := if `[<G x>] then f x else zero.
have hOn x (hx : G x) : q x=f x by rewrite /q (asboolT hx).
have hOff x (hx : ~ G x) : q x=zero by rewrite /q (asboolF hx).
change (measure_measurable mu (q @^-1` V)).
case: (pselect (V zero))=> hz.
- have he : q @^-1` V = G `&` (f @^-1` V) `|` ~` G.
    apply/seteqP; split=> x.
    + change (V (q x) -> (G x /\ V (f x)) \/ ~ G x).
      case: (pselect (G x))=> hx; last by right.
      by rewrite (hOn x hx); left.
    + change (((G x /\ V (f x)) \/ ~ G x) -> V (q x)).
      move=> [[hx hv]|hx]; first by rewrite (hOn x hx).
      by rewrite (hOff x hx).
  have hK := hB (~` G) (closed_borel_set (open_closedC hG)).
  rewrite he; exact: (@measure_measurable_union R X mu hmu _ _ hM hK).
- have he : q @^-1` V = G `&` (f @^-1` V).
    apply/seteqP; split=> x.
    + change (V (q x) -> G x /\ V (f x)).
      case: (pselect (G x))=> hx; first by rewrite (hOn x hx); split.
      by rewrite (hOff x hx); move=> /hz.
    + change (G x /\ V (f x) -> V (q x)).
      by move=> [hx hv]; rewrite (hOn x hx).
  by rewrite he.
Qed.
