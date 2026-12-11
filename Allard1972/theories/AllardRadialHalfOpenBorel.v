(** Allard (1972), proof of 5.1(1), p. 445.
    A continuous radial profile cut to the printed half-open
    interval is a Borel function on the scalar line. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import RealMetricBackground CumulativeIntegrationByParts CountableOrderIntervals
  TopologicalBorel BorelFamilyBasic BorelFunctionUP BorelFunctionBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialHalfOpenBorel.
Variables (R : realType) (r s : R).
Local Notation S := (real_line_metric R).
Variable w : S -> S.
Local Notation B := [set t : S | (r < t) && (t <= s)].

Theorem allard_radial_half_open_borel :
  continuous w -> is_borel_function (right_half_open_integrand r s w : S -> S).
Proof.
move=> continuous_w U open_U.
have B_borel : borel_set B.
  have -> : B = [set x : S | r < x] `\` [set x : S | s < x].
    apply/seteqP; split=> x.
    - move=> /andP [lower upper]; split; first exact: lower.
      apply/negP; by rewrite -leNgt.
    - move=> [lower /negP upper]; rewrite /= lower.
      by rewrite leNgt.
  exact: (borel_set_difference (open_borel_set (order_strict_upper_ray_open r))
    (open_borel_set (order_strict_upper_ray_open s))).
have inside_borel : borel_set (B `&` (w @^-1` U)).
  exact: (@borel_family_binary_intersection S setT _ (borel_sets_family S) B (w @^-1` U) B_borel
    (@continuous_borel_function S S w continuous_w U open_U)).
pose otherwise := [set t : S | ~ B t /\ U 0].
have otherwise_borel : borel_set otherwise.
  case: (pselect (U (0 : S)))=> at_zero.
  - have -> : otherwise = ~` B by apply/seteqP; split=> x; [move=> [out _] | move=> out; split].
    exact: borel_set_complement B_borel.
  - have -> : otherwise = set0 by apply/seteqP; split=> x; [move=> [_ h]; exact: at_zero h | move=> []].
    exact: open_borel_set open0.
have same : (right_half_open_integrand r s w : S -> S) @^-1` U =
    (B `&` (w @^-1` U)) `|` otherwise.
  apply/seteqP; split=> t.
  - change (U (right_half_open_integrand r s w t) -> ((B `&` (w @^-1` U)) `|` otherwise) t).
    rewrite /right_half_open_integrand; case: ifP=> hb ht.
    + by left; split.
    + right; split; last exact: ht.
      move=> inside.
      by move: hb; rewrite (inside : (r < t) && (t <= s)).
  - move=> [[hb ht]|[outside hz]]; change (U (right_half_open_integrand r s w t)).
    + by rewrite /right_half_open_integrand hb.
    + have h : (r < t) && (t <= s) = false by apply/negP.
      by rewrite /right_half_open_integrand h.
rewrite same.
exact: (@borel_family_binary_union S setT _ (borel_sets_family S) _ _ inside_borel otherwise_borel).
Qed.

End RadialHalfOpenBorel.
