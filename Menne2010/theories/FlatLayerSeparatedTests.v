(** Menne (2010), proof of 3.1, p. 379.
    Identify the constant of tangential
    integration by a fixed unit test. The resulting
    transverse measure gives the factorisation on
    smooth product tests in the local rectangle. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric FiniteNormEquivalence
  Hom NormRegularity EllipticScalarGradient CompactSupportFunctionUP RealMetricBackground
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureDensity
  MeasurePushforward MeasureIntegralUP MeasureIntegralUniqueness RadonMeasureUP SummableRealFunctionUP.
From Allard Require Import AllardWeakTopology.
From Menne2010 Require Import FlatLayerDistributionConstancy FlatLayerWeightedProjection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerSeparatedTests.
Variables (R : realType) (k l n : nat).
Local Notation E d := (R_n R d).
Local Notation P d := (@euclidean_inner_productP R d).
Local Notation X := (inner_metric_space (P n)).
Local Notation F d := (real_norm_metric_space (inner_norm_real_norm (P d))).
Local Notation S := (real_line_metric R).
Local Notation smooth d g := (norm_class_all_orders (inner_norm_real_norm (P d))
  (@scalar_absolute_value_norm R) setT g).
Local Notation lambda := (@euclidean_lebesgue_measure R k).
Variables (mu : set X -> \bar R) (K : set X) (p : X -> F k) (q : X -> F l).
Hypotheses (measure_mu : is_measure mu) (radon_mu : is_radon_measure mu) (compact_K : compact K).
Hypotheses (continuous_p : continuous p) (continuous_q : continuous q).
Local Notation muK := (measure_restrict mu K).
Local Notation tangential psi := (measure_pushforward p
  (measure_with_density muK (real_total_integrand (fun x => psi (q x))))).
Local Notation transverse phi := (measure_pushforward q
  (measure_with_density muK (real_total_integrand (fun x => phi (p x))))).

Theorem menne_flat_layer_separated_tests (A : set (F k)) (a : E k)
    (phi0 : F k -> R^o) (K0 : set (F k)) (psi : F l -> R^o) :
  open A -> connected A -> A a ->
  compact K0 -> K0 `<=` A -> smooth k phi0 ->
  compactly_supported_continuous_functions phi0 ->
  (forall x, ~ K0 x -> phi0 x = 0) -> (forall x, 0 <= phi0 x) ->
  is_measure_integral lambda (real_total_integrand phi0) (1 : R)%:E ->
  compactly_supported_continuous_functions psi -> (forall y, 0 <= psi y) ->
  (forall (C : set (F k)) (phi : F k -> R^o), compact C -> C `<=` A ->
    smooth k phi -> (forall x, ~ C x -> phi x = 0) ->
    forall i : 'I_k, is_measure_integral (tangential psi)
      (real_total_integrand (fun x => elliptic_scalar_gradient setT phi x (@coordinate_basis R k i))) 0%E) ->
  is_measure (transverse phi0) /\ is_radon_measure (transverse phi0) /\
  forall (C : set (F k)) (phi : F k -> R^o) (s : R),
    compact C -> C `<=` A -> smooth k phi ->
    compactly_supported_continuous_functions phi -> (forall x, ~ C x -> phi x = 0) ->
    is_measure_integral lambda (real_total_integrand phi) s%:E ->
    is_measure_integral muK (real_total_integrand (fun x => phi (p x)*psi (q x)))
      (s*radon_value (transverse phi0) psi)%:E.
Proof.
move=> open_A connected_A a_A compact_K0 K0_A smooth_phi0 compact_phi0
  outside_K0 positive_phi0 integral_phi0 compact_psi positive_psi zero_directional.
have locally_compact d : locally_compact (@setT (F d)) :=
  @finite_norm_locally_compact R (E d) d (@coordinate_basis R d) (@coordinate_basisP R d)
    (inner_norm (P d)) (inner_norm_real_norm (P d)).
have cont_base x : (fun y : X => (phi0 (p y) : S)) @ x --> (phi0 (p x) : S).
  exact: continuous_comp (@continuous_p x) (compact_phi0.1 (p x)).
have cont_fibre x : (fun y : X => (psi (q y) : S)) @ x --> (psi (q x) : S).
  exact: continuous_comp (@continuous_q x) (compact_psi.1 (q x)).
have [measure_t [radon_t integral_t]] := @menne_flat_layer_weighted_projection R n (F k)
  mu K p (fun x => psi (q x)) measure_mu radon_mu compact_K continuous_p
  cont_fibre (locally_compact k) (fun x => positive_psi (q x)).
have [measure_q [radon_q integral_q]] := @menne_flat_layer_weighted_projection R n (F l)
  mu K q (fun x => phi0 (p x)) measure_mu radon_mu compact_K continuous_q
  cont_base (locally_compact l) (fun x => positive_phi0 (p x)).
have [c constant] := @menne_tangential_test_constancy R k (tangential psi) A a
  measure_t radon_t open_A connected_A a_A zero_directional.
have h := constant K0 phi0 1 compact_K0 K0_A smooth_phi0 outside_K0 integral_phi0.
have constant_value := EFin_inj (measure_integral_unique h
  (radon_value_integral measure_t radon_t compact_phi0)).
rewrite mulr1 in constant_value.
have integrands : (fun x : X => psi (q x)*phi0 (p x)) = (fun x : X => phi0 (p x)*psi (q x)).
  by apply: funext=> x; rewrite mulrC.
have hq := integral_q psi compact_psi.
rewrite integrands in hq.
have transverse_value := EFin_inj (measure_integral_unique (integral_t phi0 compact_phi0) hq).
have c_value : c = radon_value (transverse phi0) psi by rewrite constant_value transverse_value.
split; first exact: measure_q.
split; first exact: radon_q.
move=> C phi s compact_C C_A smooth_phi compact_phi off_C phi_integral.
have hphi := constant C phi s compact_C C_A smooth_phi off_C phi_integral.
have value := EFin_inj (measure_integral_unique (radon_value_integral measure_t radon_t compact_phi) hphi).
have result := integral_t phi compact_phi.
by rewrite value c_value mulrC in result.
Qed.

End FlatLayerSeparatedTests.
