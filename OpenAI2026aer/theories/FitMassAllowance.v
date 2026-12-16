(** OpenAI (2026), Lemma 7.1. The horizontal error at each fitting radius *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMassAllowance.
Variables (R : realType) (M s P : R).


(** Source for [aer_fit_mass_allowance]: blueprint ce:fit.
    Accumulate the errors in the mass comparison from
    the initial radius down to the current radius. *)
Definition aer_fit_mass_allowance ell := M*(1+2*P*(1-ell/s)).

(** Source for [aer_fit_mass_start]: blueprint ce:fit.
    At the initial radius the whole allowance is the
    prescribed tolerance. *)
Lemma aer_fit_mass_start : 0 < s -> aer_fit_mass_allowance s = M.
Proof.
by move=> sp; rewrite /aer_fit_mass_allowance divff ?gt_eqF // subrr mulr0 addr0 mulr1.
Qed.

(** Source for [aer_fit_mass_advance]: blueprint ce:fit.
    Halving the radius increases the error by the
    available transport estimate. *)
Lemma aer_fit_mass_advance ell :
  aer_fit_mass_allowance ell + P*(M*(ell/s)) = aer_fit_mass_allowance (ell/2).
Proof.
have eqn : 2*((ell/2)/s) = ell/s.
  by rewrite !mulrA [2*ell]mulrC mulfK ?gt_eqF // ltr0n.
have same : aer_fit_mass_allowance ell + P*(M*(ell/s)) =
    aer_fit_mass_allowance (ell/2) + P*M*(2*((ell/2)/s)-ell/s).
  by rewrite /aer_fit_mass_allowance; ring.
by rewrite same eqn subrr mulr0 addr0.
Qed.

(** Source for [aer_fit_mass_uniform]: blueprint ce:fit.
    The same bound works for every positive radius. *)
Lemma aer_fit_mass_uniform ell :
  0 <= M -> 0 <= P -> 0 < s -> 0 <= ell ->
  aer_fit_mass_allowance ell <= (1+2*P)*M.
Proof.
move=> mp pp sp ep; rewrite /aer_fit_mass_allowance mulrC.
apply: (ler_wpM2r mp); rewrite lerD2l.
have np := mulr_ge0 (ler0n R 2) pp.
have le : 1-ell/s <= 1 by rewrite gerBl (divr_ge0 ep (ltW sp)).
by apply: le_trans (ler_wpM2l np le) _; rewrite mulr1.
Qed.
End FitMassAllowance.
