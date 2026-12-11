(** Federer (1969), 4.2.26, p. 432, (4.2.20)^nu.
    The approximation theorem in every degree, from
    the supported modular straightening argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import NuApproximationStatement NuApproximationZero
  NuStraighteningPositive NuApproximationTwoSteps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [federer_4_2_26_approximation]: the complete
    assertion (4.2.20)^nu, Federer 4.2.26, p. 432. *)
Theorem federer_4_2_26_approximation (R : realType)
    (h2 : (1 + 1 : R) != 0) n nu m :
  @nu_approximation_theorem_statement R h2 n nu m.
Proof.
move=> hNu; case: m => [|j] T e hT he.
  exists T, id, id.
  exact: (@nu_approximation_zero R h2 n nu T e hT he).
exact: (@federer_4_2_26_approximation_of_straightening R h2 n nu hNu
  (@nu_straightening_positive R h2 n nu hNu) j T e hT he).
Qed.
