(** Federer (1969), 4.1.29, p. 387, separability assertion:
    use one global Lipschitz bound for all compact supports in the
    original pair source. Monotonicity of the exact adjacent-power
    coefficient of 4.1.14, p. 371, follows from nonnegative
    natural-power monotonicity, including degree zero. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import CurrentLipschitzFlatCoefficient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [current_lipschitz_flat_coefficient_monotone]:
    the original maximum of the adjacent powers is monotone
    on the nonnegative constants, supporting 4.1.29, p. 387.
    The empty-domain zero Lipschitz constant and m = 0 remain allowed. *)
Lemma current_lipschitz_flat_coefficient_monotone (R : realType)
    m (a b : R) :
  0<=a -> 0<=b -> a<=b ->
  current_lipschitz_flat_coefficient m a<=current_lipschitz_flat_coefficient m b.
Proof.
move=> hA hB hAB; rewrite /current_lipschitz_flat_coefficient.
apply: le_max2.
- exact: (@lerXn2r R m a b hA hB hAB).
- exact: (@lerXn2r R m.+1 a b hA hB hAB).
Qed.
