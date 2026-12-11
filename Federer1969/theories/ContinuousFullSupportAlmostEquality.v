(** Federer (1969), 4.1.31(2), p. 390:
    continuous local coefficient fields that
    represent the same current agree at
    every point of an orienting patch.
    This supporting general topology inference
    uses positivity of the original measure
    on every nonempty relatively open set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ContinuousEqualizerClosed MeasureUP MeasureAlmostUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory.
Local Open Scope classical_set_scope.

(** Source for [continuous_full_support_almost_equal]:
    the pointwise overlap equation p1 eta1
    equals p2 eta2 in 4.1.31(2),
    p. 390, from almost equality
    and the original positive measure of
    every nonempty orienting patch. *)
Theorem continuous_full_support_almost_equal
    (R : realType) (X Y : topologicalType)
    (mu : set X -> \bar R) (f g : X -> Y) :
  is_measure mu -> hausdorff_space Y ->
  (forall O : set X, open O -> O !=set0 -> (0 < mu O)%E) ->
  continuous f -> continuous g ->
  measure_almost_everywhere mu [set x | f x = g x] ->
  forall x, f x = g x.
Proof.
move=> hMu hY hPositive hF hG hAlmost x.
case: (pselect (f x = g x))=> hEqual; first exact hEqual.
have hOpen := closed_openC (continuous_equalizer_closed hY hF hG).
have hNonempty : (~` [set y | f y = g y]) !=set0 by exists x.
have hMass := hPositive _ hOpen hNonempty.
change (mu (~` [set y | f y = g y]) = 0%E) in hAlmost.
by rewrite hAlmost ltxx in hMass.
Qed.
