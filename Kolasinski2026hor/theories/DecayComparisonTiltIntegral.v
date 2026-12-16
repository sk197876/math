(** Kolasiński, Definition 9.8 and Lemma 9.17. Identify the
    integral of the squared comparison tilt on the actual
    cylinder with the square of the normalised excess. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureSubsetIntegral MeasureDensity MeasureDensityUP RestrictedIntegralIdentity
  RadonMeasureUP RadonBorelRegularity RadonCompactRestriction RestrictedUpperIntegral
  RealPower RealPowerHalfNatural SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds.
From MK2 Require Import HeightCylinderGeometry Section8FieldTiltMeasures DecayExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonTiltIntegral.
Variables (R : realType) (m n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (T : GA) (V : set GB -> \bar R) (rho : R) (f : GB -> R).
Local Notation C := (@mk2_closed_cylinder R n m T (0:X) rho rho).
Local Notation B := (pi @^-1` C).
Local Notation cut := (measure_restrict V B).
Local Notation tilt := (real_total_integrand f).
Local Notation I := (measure_subset_upper_integral V B tilt).
Local Notation psi := (fine (@mk2_9_8_normalised_excess R rho m I)).

Theorem mk2_9_17_comparison_tilt_cylinder_integral :
  0 < rho -> is_varifold V -> continuous (f : GB -> R^o) -> (forall z, 0 <= f z) ->
  is_varifold cut /\ (cut setT < +oo)%E /\ 0 <= psi /\
  is_measure_integral cut tilt (rho^+m*psi^+2)%:E.
Proof.
move=> rho0 is_V cont f0.
have [measure_V radon_V] := is_V.
have compact_C := @mk2_closed_cylinder_compact R n m T (0:X) rho rho.
have compact_B := @grassmann_bundle_point_proper R n m C compact_C.
have measured_B := radon_compact_measurable measure_V radon_V compact_B.
have is_cut : is_varifold cut.
  split; first exact: measure_restrict_is_measure.
  exact: (radon_measure_compact_restriction measure_V radon_V compact_B).
have finite : (cut setT < +oo)%E.
  rewrite /measure_restrict setIT; exact: (radon_compact_finite radon_V compact_B).
have [actual nonnegative] := @mk2_restricted_field_integral R n m V is_V C compact_C f cont f0.
rewrite (measure_with_density_laws V tilt B) in actual nonnegative.
have exact_I := measure_upper_integral_unique (measure_upper_integral_specification _ _) actual.2.1.
rewrite (restricted_upper_integral_zero_extension measure_V tilt measured_B) in exact_I.
change (I = (fine I)%:E) in exact_I.
have finite_I : (0 <= I < +oo)%E by rewrite exact_I lee_fin nonnegative ltry.
have [psi0 [_ square]] := @mk2_9_8_normalised_excess_square R rho m I rho0 finite_I.
have power_square : (real_power rho (m%:R/2))^+2 = rho^+m.
  by rewrite (@real_power_half_natural R rho m rho0) -exprM [(m*2)%N]mulnC exprM sqr_sqrtr ?ltW.
rewrite exprMn power_square in square.
by split=> //; split=> //; split=> //; rewrite -square exact_I.
Qed.

End DecayComparisonTiltIntegral.
