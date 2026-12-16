(** OpenAI (2026), Propositions 7.3 and 7.4.
    The relative supremum of the displacement. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RelativeHeight.
Variables (R : realType) (X : Type) (Y : set X) (t z : X -> R).
Variable r : R.
Local Notation inside := (Y `&` [set x | t x < r^+2]).

(** Source for [aer_relative_height]: blueprint in:new-variables,
    definition of the relative height delta. Here t denotes the
    square of the base distance. *)
Definition aer_relative_height := sup (z @` inside)/r.

Local Notation d := aer_relative_height.

(** Source for [aer_relative_height_bounds]: blueprint ce:weights,
    eq:ce:height. Use the quadratic bound of Proposition 7.3 and
    choose a point at more than half the supremum. *)
Theorem aer_relative_height_bounds (D : R) :
  0 < r -> 0 <= D -> (exists x, inside x /\ 0 < z x) ->
  (forall x, inside x -> z x <= D*t x) ->
  [ /\ 0 < d <= D*r, (forall x, inside x -> z x <= d*r) &
    exists x, [ /\ inside x, 0 < z x & d*r < 2*z x ] ].
Proof.
move=> rp dp [x [ix pos]] high.
pose A := z @` inside.
have start : A (z x) by exists x.
have has : A !=set0 by exists (z x).
have ub : ubound A (D*r^+2).
  move=> a [y iy <-].
  exact (le_trans (high y iy) (ler_wpM2l dp (ltW iy.2))).
have bounded : has_ubound A by exists (D*r^+2).
have posA := lt_le_trans pos (ub_le_sup bounded start).
have eqn : d*r = sup A by rewrite /aer_relative_height divfK ?(gt_eqF rp).
split.
- rewrite /aer_relative_height (divr_gt0 posA rp) /= ler_pdivrMr //.
  by rewrite -mulrA -expr2; exact (ge_sup has ub).
- move=> y iy; rewrite eqn; apply: (ub_le_sup bounded); by exists y.
have half : 0 < sup A/2 by rewrite divr_gt0.
have [b [y iy yb] near] := sup_adherent half (conj has bounded).
exists y; rewrite eqn yb; split=> //; by lra.
Qed.

End RelativeHeight.
