(** OpenAI (2026), Lemma 7.1. Relative displacement at an arbitrary radius *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct ComplexScalarUP
  ComplexScalarSealed RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitSetup FitLocalImprovement FitHeightStep FitThreshold
  FitConstants.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStepSize.
Variables (R : realType) (m l Q j : nat).
Variable Z : @aer_fit_setup R m l Q j.
Local Notation D := (aer_fit_period_size Z).
Local Notation B := (aer_fit_band_price Z).
Local Notation K0 := (aer_fit_ring_bound Z).
Local Notation constant := (aer_fit_mass_floor Z).
Local Notation eps := (aer_fit_principal_limit Z).
Local Notation alpha := (aer_fit_slope_limit Z).
Local Notation limit := (aer_fit_step_limit Z).
Local Notation inner := ((D^+m)^-1*(constant/2)).
Local Notation A := (@aer_fit_cell_price R m l Q K0).
Local Notation beta := (@aer_fit_height_factor R j).
Local Notation update := (@aer_fit_improvement_cost R m l j B A inner eps alpha).
Local Notation inc := ( `|update.1*beta|).
Variables (C M s ell : R).
Local Notation u := (M*(ell/s)^+j.-1).
Local Notation amp := (beta*u).
Hypotheses (mp : 0 < M) (ep : 0 < ell) (es : ell <= s)
  (tol : aer_fit_setup_limits Z C M).


(** Source for [aer_fit_relative_size]: blueprint ce:fit.
    Only the ratio of the two radii is raised to a
    power. The estimate therefore persists when the
    initial cylinder shrinks. *)
Lemma aer_fit_relative_size : 0 < u <= M.
Proof.
have sp := lt_le_trans ep es.
have ratio : 0 < ell/s <= 1 by rewrite divr_gt0 // ler_pdivrMr // mul1r.
have val : (ell/s)^+j.-1 <= 1
  := exprn_ile1 _ (ltW (andP ratio).1) (andP ratio).2.
apply/andP; split.
- exact (mulr_gt0 mp (exprn_gt0 j.-1 (andP ratio).1)).
by apply: le_trans (ler_wpM2l (ltW mp) val) _; rewrite mulr1.
Qed.

(** Source for [aer_fit_step_size]: blueprint ce:fit.
    The displacement in the cell controls both the
    support height and the size of the nonlinear
    correction in periodic coordinates. *)
Theorem aer_fit_step_size :
  [ /\ 0 < amp, amp*(D*ell) <= ell, 0 <= amp <= 1,
    0 <= amp <= limit & alpha/2+update.1*amp <= alpha ].
Proof.
have [up um] := andP aer_fit_relative_size.
have ap := mulr_gt0 (@aer_fit_height_factor_positive R j) up.
have range : 0 <= u <= M by rewrite (ltW up) um.
have le := aer_fit_tolerance_displacement tol range.
have [one _ _ _ _] := aer_fit_setup_bounds Z.
split=> //.
- rewrite mulrA.
  by apply: le_trans (ler_wpM2r (ltW ep) le) _; rewrite mul1r.
- rewrite (ltW ap).
  apply: le_trans _ le.
  by apply: le_trans _ (ler_wpM2l (ltW ap) one); rewrite mulr1.
- by rewrite (ltW ap) (aer_fit_tolerance_density tol range).
exact (aer_fit_tolerance_update tol range).
Qed.

(** Source for [aer_fit_increment_size]: blueprint ce:fit.
    In the bound for a single increment the fixed
    geometric factor is absorbed into the constant. *)
Lemma aer_fit_increment_size : update.1*amp <= inc*u.
Proof.
rewrite mulrA.
exact (ler_wpM2r (ltW (andP aer_fit_relative_size).1) (ler_norm _)).
Qed.
End FitStepSize.
