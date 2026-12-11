(** Allard (1972), proof of 5.2(2)(b), p. 447.
    The constant radial distribution agrees with its
    continuous-test integrals on each compact subset
    of the open radial interval. Localise the signed
    measures before applying the approximation from 5.1(1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology normedtype.
From Federer Require Import RealMetricBackground RealNormUP NormRegularity NormRegularityBilinear
  MeasureUP MeasureBasic MeasureDensity MeasureIntegralUP MeasureIntegralUniqueness RadonMeasureUP
  RadonBorelRegularity EuclideanLebesgueHaar SummableRealFunctionUP ContinuousRealIntegrandMeasurable
  ContinuousRadonDensity RealFiniteDensityIntegral CompactSupportFunctionUP CompactSupportProducts
  MeasurableFunctionUP.
From Allard Require Import AllardWeakTopology AllardRadialCompactApproximation AllardRadialScalarLocalisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalSignedContinuous.
Variables (R : realType) (I : finType).
Local Notation S := (real_line_metric R).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Variables (beta : I -> set S -> \bar R) (c : I -> R) (O : set S).

Theorem allard_radial_signed_identity_continuous_on :
  open O -> (forall i, is_measure (beta i)) -> (forall i, is_radon_measure (beta i)) ->
  (forall phi : S -> R, norm_class_all_orders hAbs hAbs setT phi -> KC phi ->
     real_function_support phi `<=` O -> \sum_i c i * radon_value (beta i) phi = 0) ->
  forall theta : S -> R, KC theta -> real_function_support theta `<=` O ->
    \sum_i c i * radon_value (beta i) theta = 0.
Proof.
move=> open_O measure_beta radon_beta smooth_identity theta compact_theta theta_O.
have [chi [compact_chi smooth_chi chi_O range_chi on_theta]] :=
  @allard_radial_scalar_localisation R O (real_function_support theta) open_O compact_theta.2 theta_O.
pose nu i := measure_with_density (beta i) (real_total_integrand chi).
have chi0 t := (andP (range_chi t)).1.
have nonnegative i := @continuous_radon_density_nonnegative R S (beta i) (measure_beta i) chi chi0.
have measure_nu i := measure_with_density_is_measure (measure_beta i) (nonnegative i).
have [open_layers compact_superset cover_layers] := @real_interval_cover R.
pose W := @real_interval_sequence R.
have compact_choice j : exists C : set S, compact C /\ W j `<=` C.
  by have [C hc hWC] := compact_superset j; exists C.
have [C compact_C] := choice compact_choice.
have cover_W : setT `<=` \bigcup_j W j.
  by move=> x _; have [j hx] := cover_layers x; exists j.
have cover_C : setT `<=` \bigcup_j C j.
  by move=> x /cover_W [j _ hx]; exists j=> //; exact: (compact_C j).2 x hx.
have radon_nu i : is_radon_measure (nu i).
  exact: (@continuous_radon_density_radon R S (beta i) (measure_beta i) (radon_beta i) chi compact_chi.1 chi0
    C W (fun j => (compact_C j).1) open_layers (fun j => (compact_C j).2) cover_C cover_W).
have values i (phi : S -> R) : KC phi ->
    radon_value (nu i) phi = radon_value (beta i) (fun t => phi t*chi t).
  move=> compact_phi.
  have on_beta f : continuous (f : S -> S) ->
      is_measure_measurable_function (beta i) (real_total_integrand f).
    exact: (@continuous_real_integrand_measurable R S (beta i) f (measure_beta i)
      (radon_borel_regular (measure_beta i) (radon_beta i))).
  have weighted := radon_value_integral (measure_nu i) (radon_nu i) compact_phi.
  have transport := (@real_finite_density_integral_iff R S (beta i) (nu i) (measure_beta i) chi phi
    (measure_with_density_laws (beta i) _) (on_beta chi compact_chi.1) (nonnegative i)
      (on_beta phi compact_phi.1) _).1 weighted.
  have product := compact_support_continuous_multiplier compact_phi.1 compact_chi.
  have original := radon_value_integral (measure_beta i) (radon_beta i) product.
  exact: EFin_inj (measure_integral_unique transport original).
have identity phi : norm_class_all_orders hAbs hAbs setT phi -> KC phi ->
    \sum_i c i * radon_value (nu i) phi = 0.
  move=> smooth_phi compact_phi.
  have smooth_product j : norm_class hAbs hAbs setT (fun t => phi t*chi t) j.
    exact: (@norm_class_scalar_product R R^o R^o abs abs hAbs hAbs setT phi chi j
      (smooth_phi j) (smooth_chi j)).
  have support_product := subset_trans (@real_product_support_right R S phi chi) chi_O.
  under eq_bigr do rewrite (values _ phi compact_phi).
  exact: smooth_identity smooth_product (compact_support_continuous_multiplier compact_phi.1 compact_chi)
    support_product.
have result := @allard_radial_extend_compact_signed_identity R I nu c measure_nu radon_nu identity theta compact_theta.
have unchanged : (fun t : S => theta t*chi t) = theta.
  apply: funext=> t; case: (pselect (real_function_support theta t))=> inside.
  - by rewrite (on_theta t inside) mulr1.
  - by rewrite (real_function_zero_off_support inside) mul0r.
apply: etrans _ result; apply: eq_bigr=> i _.
by rewrite (values i theta compact_theta) unchanged.
Qed.

End ConicalSignedContinuous.
