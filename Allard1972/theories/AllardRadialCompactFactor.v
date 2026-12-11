(** Allard (1972), proof of 5.1(1), p. 445.
    Extend the integrating factor on the positive compact
    interval to a compact continuous test. The extension
    has the same values at both endpoints. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra.
From Federer Require Import RealMetricBackground StieltjesSubstitution SegmentRetractionTopology
  ScalarIntervalLipschitzAbsoluteContinuity MetricCurveAbsoluteContinuityBasic RealAbsoluteContinuityBasic
  CompactSupportFunctionUP CompactSupportFunctionLattice.
From Allard Require Import AllardRadialFactorDerivative AllardRadialIntervalCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialCompactFactor.
Variables (R : realType) (k : nat) (r s L : R).
Local Notation S := (real_line_metric R).
Variable u : S -> R.
Local Notation f := (@allard_radial_factor R k u).
Local Notation h := (fun t : S => t*f t).

Theorem allard_radial_compact_factor :
  0 < r -> r <= s -> 0 <= L ->
  (forall x y : S, r <= x <= s -> r <= y <= s -> `|h x-h y| <= L * `|x-y|) ->
  exists w : S -> R, compactly_supported_continuous_functions w /\
    forall t : S, r <= t <= s -> w t = f t.
Proof.
move=> r0 rs L0 bound.
pose c := @segment_retraction R r s.
pose H t : R := h (c t).
have continuous_c : continuous (c : S -> S) := @segment_retraction_continuous R r s.
have ac_h := (@metric_absolute_continuity_real_agreement R h r s).1
  (@scalar_interval_lipschitz_absolute_continuity R h L r s L0 bound).
have continuous_H : continuous (H : S -> S).
  exact: (@segment_retracted_curve_continuous R h r s rs (real_absolute_continuity_continuous ac_h)).
have positive_c (t : S) : 0 < c t := lt_le_trans r0 (andP (@segment_retraction_bounds R r s t rs)).1.
pose F (t : S) := H t/(c t).
have continuous_F : continuous (F : S -> S).
  move=> t; rewrite /F.
  apply: (@continuousM R S H (fun x : S => (c x)^-1) t); first exact: continuous_H.
  apply: (@continuousV R S c t).
  - by rewrite gt_eqF.
  - exact: (@continuous_c t).
pose chi := @allard_radial_interval_cutoff R (r-1) s 0.
have [compact_cutoffs _ _ _] := @allard_radial_interval_cutoff_laws R (r-1) s.
have compact_chi := compact_cutoffs 0%N.
pose w (t : S) := F t*chi t.
exists w; split.
- split.
  + move=> t; exact: (@continuousM R S F chi t (@continuous_F t) (compact_chi.1 t)).
  + by apply: (@compact_support_unary_operation R S chi w compact_chi.2)=> t h0; rewrite /w h0 mulr0.
- move=> t inside.
  have /andP [rt ts] := inside.
  have t0 := lt_le_trans r0 rt.
  have chi_one : chi t = 1.
    rewrite /chi /allard_radial_interval_cutoff ?natr1 !mul1r.
    have lower : (1 : R) <= t-(r-1) by lra.
    have upper : (1 : R) <= 1+(s-t) by lra.
    by rewrite (max_r (le_trans ler01 lower)) (max_r (le_trans ler01 upper))
      (min_l lower) (min_l upper) mul1r.
  by rewrite /w chi_one mulr1 /F /H /c (segment_retraction_id inside) mulrAC mulfV ?gt_eqF // mul1r.
Qed.

End RadialCompactFactor.
