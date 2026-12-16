(** OpenAI (2026), Lemma 7.1. The period and the constants for the iterative construction *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct ComplexScalarUP
  ComplexScalarSealed RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitHistory FitPeriod FitCutoffs FitRingSquare
  FitPositiveTest FitChoice FitOrders FitFieldPrices FitRowEstimate FitCylinderMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitSetup.
Variables (R : realType) (m l Q j : nat).
Local Notation E d := (R_n R d).
Local Notation coeff := ({ffun 'I_m -> int} -> ComplexScalars.C R).
Local Notation n := (m+l)%N.
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation orders := (@aer_fit_gain_order m j).
Local Notation d0 := (@aer_fit_cutoff_order m j).
Local Notation cap := (@aer_fit_mass_budget R m Q).


(** Source for [aer_fit_cell_price]: blueprint eq:ce:moment.
    A unit bound for the graph suffices to choose the
    budget for all projected fields. *)
Definition aer_fit_cell_price (K0 : R) :=
  @aer_fit_field_price R m (1+m%:R*1) (m%:R*(m%:R*(1*n%:R)))
    (@aer_fit_energy_price R l K0 (m%:R*(m%:R*1))) cap.

(** Source for [aer_fit_cell_price_positive]: blueprint eq:ce:moment.
    The mass budget contains a positive dimensional
    factor, and the maximum is at least one. *)
Lemma aer_fit_cell_price_positive K0 : 0 < aer_fit_cell_price K0.
Proof.
have pos := @aer_fit_mass_budget_positive R m Q.
rewrite /aer_fit_cell_price /aer_fit_field_price.
apply: mulr_gt0; last by rewrite !lt_max ltr01.
have two : 0 < (2:R) by rewrite ltr0n.
exact (mulr_gt0 (mulr_gt0 (mulr_gt0 (exprn_gt0 m two) two) two) pos).
Qed.

(** Source for [aer_fit_setup]: blueprint ce:fit.
    The cutoffs, the order in the Fourier estimates
    and the constants in the inverse problem are fixed
    before the choice of the initial radius. *)
Record aer_fit_setup : Type := {
  aer_fit_box_size : R;
  aer_fit_period_size : R;
  aer_fit_scale_price : R;
  aer_fit_band_family : nat -> coeff;
  aer_fit_outer_bump : coeff;
  aer_fit_band_price : R;
  aer_fit_root_weight : E m -> R;
  aer_fit_weight_square : E m -> R;
  aer_fit_weight_gradient : E m -> Hom (E m) R^o;
  aer_fit_ring_bound : R;
  aer_fit_mass_floor : R;
  aer_fit_floor_test : E m -> R;
  aer_fit_principal_limit : R;
  aer_fit_step_limit : R;
  aer_fit_slope_limit : R;
  aer_fit_setup_dimension : (0 < m)%N;
  aer_fit_setup_order : (m+4 <= j)%N;
  aer_fit_setup_supply : @aer_fit_scale_supply R m (j%:Z+1+2)
    aer_fit_box_size aer_fit_scale_price;
  aer_fit_setup_price : 0 < aer_fit_scale_price;
  aer_fit_setup_large : 2 <= aer_fit_period_size;
  aer_fit_setup_wide : 128*aer_fit_period_size^-1 < aer_fit_box_size;
  aer_fit_setup_room : 4*(128*aer_fit_period_size^-1) < pi;
  aer_fit_setup_unit : 128*aer_fit_period_size^-1 <= 1;
  aer_fit_setup_family : @aer_fit_cutoffs R m d0 aer_fit_period_size^-1
    aer_fit_band_family aer_fit_outer_bump aer_fit_band_price;
  aer_fit_setup_ring : @aer_fit_ring_test R m aer_fit_period_size^-1
    aer_fit_root_weight aer_fit_weight_square aer_fit_weight_gradient aer_fit_ring_bound;
  aer_fit_setup_test : @aer_fit_positive_test R m aer_fit_mass_floor aer_fit_floor_test;
  aer_fit_setup_parameters : @aer_fit_parameters R m l j%:Z orders aer_fit_band_price
    (aer_fit_cell_price aer_fit_ring_bound)
    ((aer_fit_period_size^+m)^-1*(aer_fit_mass_floor/2)) aer_fit_principal_limit
    aer_fit_step_limit aer_fit_slope_limit
}.

(** Source for [aer_fit_setup_exists]: blueprint ce:fit.
    The lower mass bound in the Fourier variables
    includes the volume factor of the period. *)
Theorem aer_fit_setup_exists :
  (0 < m)%N -> (m+4 <= j)%N -> inhabited aer_fit_setup.
Proof.
move=> mp order.
have [p [D [K [kp large wide room [unit supply]]]]] := @aer_fit_period R m j order.
have dp : 0 < D := lt_le_trans (ltac:(by rewrite ltr0n) : (0:R) < 2) large.
have rp : 0 < D^-1 by rewrite invr_gt0.
have [cuts [bump [B family]]] := @aer_fit_cutoffs_exist R m d0 D^-1 rp mp room.
have [chi [c [dc [K0 ring0]]]] := @aer_fit_ring_test_exists R m D^-1 rp.
have [constant [u0 test]] := @aer_fit_positive_test_exists R m.
have cp : 0 < constant by case: test.
have inner : 0 < (D^+m)^-1*(constant/2) by rewrite mulr_gt0 ?invr_gt0 ?exprn_gt0 ?divr_gt0.
have [idx _ _ _ _] := @aer_fit_orders m j order.
have [eps [limit [alpha par]]] :=
  @aer_fit_choose_parameters R m l j%:Z orders B (aer_fit_cell_price K0) _
    idx (aer_fit_cutoff_price family) inner.
constructor.
exact (@Build_aer_fit_setup p D K cuts bump B chi c dc K0 constant u0 eps limit alpha
  mp order supply kp large wide room unit family ring0 test par).
Qed.
End FitSetup.
