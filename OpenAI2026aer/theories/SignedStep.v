(** OpenAI (2026), Theorem 3.1. The constants in the induction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From OpenAI2026aer Require Import ExcessApplication.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SignedStep.
Variables (R : realType) (n m : nat) (curved : bool) (j q : nat) (k kappa : R).

(** Source for [aer_signed_step]: blueprint ex:bands and
    pk:completion. Choose the coefficient of the scalar
    inequality before the coefficient of the curvature
    term. The order of the constants is part of the
    assertion. *)
Definition aer_signed_step :=
  exists C0 Qmin : R, 1 <= C0 /\ 1 <= Qmin /\
  forall Q0, Qmin <= Q0 -> exists (C c0 L2 c : R) (N0 : nat),
  1 <= C /\ 0 < c0 /\ 1 <= L2 /\ 0 < c /\
  forall eps, 0 < eps <= 1/80 -> exists t0, 1 < t0 /\
    @aer_excess_application R n m curved j q k kappa Q0 C C0 c0 L2 c N0 eps t0.
End SignedStep.
