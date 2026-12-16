(** OpenAI (2026), Lemma 6.2. Estimate of the projected mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.
From OpenAI2026aer Require Import PackingForest PackingDensities
  FluxDescendants FluxThreshold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxHighMass.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

Hypothesis forest : aer_packing_forest Q depth.
Variable R : realType.
Local Notation measure := (set X -> \bar R).
Local Notation fstQ := (@aer_packing_first X J Q depth).
Local Notation region A := (\bigcup_(i in A) Q i).
Local Open Scope ereal_scope.
Variables (A : set J) (d : J -> R).
Variables (mu vol N : measure).
Hypothesis dens : @aer_packing_densities X J Q R A d mu vol.
Local Notation high i b := (region (@aer_flux_dense X J Q R A d i b)).

(** Source for [aer_flux_high_mass]: blueprint eq:pk:bad-volume
    and eq:pk:bad-mass. The measure mu is the full energy
    on the base. It includes the variation of the mass error.
    The measure N is the projected mass. *)
Lemma aer_flux_high_mass (i : J) (L e v w u : R) (r : nat) :
    (2 <= L)%R -> (0 < e)%R -> (0 < v)%R ->
    (e <= (L^+(r+4+2))^-1)%R ->
    mu (Q i) = u%:E -> (u <= L^+2* e* v)%R ->
    (forall H, H `<=` Q i -> N H <= L%:E* vol H + mu H) ->
    N (high i (L^+(r+4+2)* e)%R) = w%:E ->
    (L/v* w <= (L^+r)^-1)%R.
Proof.
move=> size ep vp small mass cap order value.
have lp := lt_le_trans (ltr0n R 2) size.
pose b := (L^+(r+4+2)* e)%R.
pose a := ((L^+(r+4))^-1* v)%R.
pose H := high i b.
have bp : (0 < b)%R := mulr_gt0 (exprn_gt0 _ lp) ep.
have sub : H `<=` Q i := @aer_flux_inside X J Q R A d i b.
have hv := @aer_flux_dense_volume X J Q depth forest R A d mu vol dens i b bp.
have hv1 : vol H <= a%:E.
  rewrite mass -EFinM in hv.
  apply: le_trans hv _; rewrite lee_fin.
  exact (aer_flux_dense_ratio (r+4)%N lp ep cap).
have defect := aer_flux_defect_ratio lp vp small cap.
apply: (@aer_flux_projected_mass R L v a w u r size vp (lexx _) defect).
have nn : 0 <= L%:E by rewrite lee_fin; exact (ltW lp).
have [mm _ _ _] := dens.
have h := le_trans (order H sub)
  (leeD (lee_wpmul2l nn hv1) (measure_mono mm sub)).
by rewrite /H /b value mass -EFinM -EFinD lee_fin in h.
Qed.
End FluxHighMass.
