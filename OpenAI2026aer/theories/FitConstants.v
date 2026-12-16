(** OpenAI (2026), Lemma 7.1. Uniform bounds at the chosen period *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct ComplexScalarUP
  ComplexScalarSealed RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitChoice FitRowEstimate FitCylinderMass FitSetup
  FitLocalImprovement FitHeightStep FitMassPrice FitMassAllowance FitMomentTests FitThreshold.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitConstants.
Variables (R : realType) (m l Q j : nat).
Local Notation cap := (@aer_fit_mass_budget R m Q).
Variable Z : @aer_fit_setup R m l Q j.
Local Notation D := (aer_fit_period_size Z).
Local Notation rho := (D^-1).
Local Notation K := (aer_fit_scale_price Z).
Local Notation B := (aer_fit_band_price Z).
Local Notation K0 := (aer_fit_ring_bound Z).
Local Notation constant := (aer_fit_mass_floor Z).
Local Notation eps := (aer_fit_principal_limit Z).
Local Notation alpha := (aer_fit_slope_limit Z).
Local Notation limit := (aer_fit_step_limit Z).
Local Notation inner := ((D^+m)^-1*(constant/2)).
Local Notation energy := (@aer_fit_energy_price R l K0 (m%:R*(m%:R*1))).
Local Notation A := (@aer_fit_cell_price R m l Q K0).
Local Notation beta := (@aer_fit_height_factor R j).
Local Notation update := (@aer_fit_improvement_cost R m l j B A inner eps alpha).
Local Notation inc := ( `|update.1*beta|).
Local Notation slope := (2*D* l%:R*inc).
Local Notation window := (2*K*inc).
Local Notation phase := (@aer_fit_mass_price R m cap slope beta energy).
Local Notation height := (D*(beta+ l%:R*inc)).
Local Notation test := ( `|@aer_fit_moment_cost R m D*update.2*beta^+2|).


(** Source for [aer_fit_setup_limits]: blueprint ce:fit.
    Each term is evaluated at the constants of this
    particular system of cutoffs. *)
Definition aer_fit_setup_limits :=
  @aer_fit_tolerances R D slope window phase height test
    constant beta alpha limit update.1.

(** Source for [aer_fit_setup_choice]: blueprint ce:fit.
    The choice is independent of the fitting radius
    and of the centre of the base ball. *)
Lemma aer_fit_setup_choice :
  exists C M0, [ /\ 0 < C, 0 < M0 &
    forall M, 0 < M <= M0 -> aer_fit_setup_limits C M ].
Proof.
have pos : 0 < constant by case: (aer_fit_setup_test Z).
have par := aer_fit_setup_parameters Z.
exact (@aer_fit_choose_tolerances R D slope window phase height test
  constant beta alpha limit update.1 pos (andP (aer_fit_slope_small par)).1
  (aer_fit_threshold_positive par)).
Qed.

(** Source for [aer_fit_setup_bounds]: blueprint ce:fit.
    The bounds for the slope and the mass transport
    cost are nonnegative also when the codimension is
    zero. *)
Lemma aer_fit_setup_bounds :
  [ /\ 1 <= D, 0 < D, 0 < rho, 0 <= slope & 0 <= phase ].
Proof.
have one : (1:R) <= 2 by change ((1%:R:R) <= 2%:R); rewrite ler_nat.
have large := le_trans one (aer_fit_setup_large Z).
have dp := lt_le_trans ltr01 large.
have rp : 0 < rho by rewrite invr_gt0.
have sp : 0 <= slope by rewrite !mulr_ge0 ?normr_ge0 ?ler0n ?ltW.
split=> //.
exact (@aer_fit_mass_price_ge0 R m cap slope beta energy
  (ltW (@aer_fit_mass_budget_positive R m Q)) sp
  (ltW (@aer_fit_height_factor_positive R j))).
Qed.

(** Source for [aer_fit_setup_mass]: blueprint ce:fit.
    The transported error is below both thresholds
    needed in the next step. *)
Lemma aer_fit_setup_mass C M s ell :
  0 <= M -> 0 < s -> 0 <= ell -> aer_fit_setup_limits C M ->
  let delta := @aer_fit_mass_allowance R M s phase ell in
  delta <= C*M /\ delta <= constant/2.
Proof.
move=> mp sp ep tol.
have [_ _ _ _ pp] := aer_fit_setup_bounds.
have le := @aer_fit_mass_uniform R M s phase ell mp pp sp ep.
exact (conj (le_trans le (ler_wpM2r mp (aer_fit_tolerance_mass tol)))
  (le_trans le (aer_fit_tolerance_origin tol))).
Qed.
End FitConstants.
