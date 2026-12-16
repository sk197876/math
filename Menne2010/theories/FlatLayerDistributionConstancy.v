(** Menne (2010), proof of 3.1, p. 379.
    A tangential measure whose distributional derivatives
    all vanish on a connected open set is a constant
    multiple of Lebesgue measure on the smooth tests
    supported there. This is the scalar constancy step
    for each transverse test in the local product. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerNorm HilbertFormCompactness Hom RealNormUP NormMetric NormOpenDomainLaws NormRegularity
  NormDifferentialUP SmoothCompactSet SmoothFunctionSpaceUP SmoothFunctionSpaceSealed
  SmoothFunctionSupport SmoothFunctionDerivativesSealed SmoothTestSpaces SmoothTestEvaluation
  SmoothTestRepresentation SmoothTestTopology Distributions DistributionDirectionalDerivative
  EllipticScalarGradient EllipticScalarTestValues ScalarIntegralDistribution GlobalDistributionConstancy
  ScalarNormMetricCompleteness ContinuousRealDual EuclideanLebesgueDimensions
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic RadonMeasureUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerDistributionConstancy.
Variables (R : realType) (k : nat).
Local Notation X := (R_n R k).
Local Notation N := (inner_norm (@euclidean_inner_productP R k)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R k)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation S := R^o.
Local Notation NS := (fun t : S => `|t|).
Local Notation U := (@setT X).
Local Notation hU := (fun x : X => fun _ : True => norm_full_domain_interior N x).
Local Notation E := (@distribution_smooth_space R X S N NS hN hS U hU).
Local Notation ev := (@distribution_smooth_value R X S N NS hN hS U hU).
Local Notation hE := (@distribution_smooth_laws R X S N NS hN hS U hU).
Local Notation D := (@distribution_smooth_derivatives R X S N NS hN hS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X S N NS hN hS U hU).
Local Notation DT := (smooth_test_space hE).
Local Notation value := (smooth_test_value hE).
Local Notation support := (@smooth_function_support R X S N hN U DT value).
Local Notation d v := (@distribution_test_directional_derivative R X S N NS hN hS U hU E ev hE D hD v).
Local Notation SO := (smooth_test_opens hE hD).
Local Notation hSO := (smooth_test_final_topology_laws hE hD).1.
Local Notation eD := (@continuous_real_dual_evaluation R DT SO hSO).
Local Notation lambda := (@euclidean_lebesgue_measure R k).

Theorem menne_tangential_test_constancy (rho : set XT -> \bar R) (A : set XT) (a : X) :
  is_measure rho -> is_radon_measure rho -> open A -> connected A -> A a ->
  (forall (K : set XT) (phi : X -> S), compact K -> K `<=` A ->
    norm_class_all_orders hN hS U phi -> (forall x, ~ K x -> phi x = 0) ->
    forall i : 'I_k, is_measure_integral rho
      (real_total_integrand (fun x => elliptic_scalar_gradient U phi x (@coordinate_basis R k i))) 0%E) ->
  exists c : R, forall (K : set XT) (phi : X -> S) v,
    compact K -> K `<=` A -> norm_class_all_orders hN hS U phi ->
    (forall x, ~ K x -> phi x = 0) -> is_measure_integral lambda (real_total_integrand phi) v%:E ->
    is_measure_integral rho (real_total_integrand phi) (c*v)%:E.
Proof.
move=> measure_rho radon_rho open_A connected_A a_A vanishes.
have [T represents] := @scalar_integral_distribution_exists R X N hN rho measure_rho
  (radon_open_measurable radon_rho) (radon_compact_finite radon_rho) E ev hE D hD.
have annihilates i (p : DT) : support p `<=` A -> eD T (d (@coordinate_basis R k i) p) = 0.
  move=> p_A.
  have p_smooth := smooth_function_evaluation_smooth hE (smooth_test_inclusion hE p).
  have p_off x : ~ support p x -> value p x = 0.
    move=> outside; case: (pselect (value p x = 0))=> // nonzero.
    by exfalso; apply: outside; exact: smooth_function_nonzero_in_support Logic.I nonzero.
  have zero := vanishes _ _ (smooth_test_support_compact hE p) p_A p_smooth p_off i.
  have same : value (d (@coordinate_basis R k i) p) =
      (fun x => elliptic_scalar_gradient U (value p) x (@coordinate_basis R k i)).
    by apply: funext=> x; exact: (@elliptic_test_directional_gradient R k U hU p x _ Logic.I).
  have h := represents (d (@coordinate_basis R k i) p).
  rewrite same in h.
  exact: (EFin_inj (measure_integral_unique h zero)).
have [alpha [_ constant]] := @global_distribution_annihilating_derivatives_constant R k S NS hS
  (@scalar_norm_metric_complete R) E ev hE D hD (eD T) (continuous_real_dual_member_continuous T)
  A open_A connected_A a a_A annihilates.
exists (alpha 1)=> K phi v compact_K K_A smooth_phi off_K integral_phi.
pose C := @Build_smooth_compact_set R X N hN U K (fun _ _ => Logic.I) compact_K.
have [p values_p] := @smooth_test_represents_compact_function R X S N NS hN hS U E ev hE C phi smooth_phi off_K.
have value_eq : value p = phi by apply: funext=> x; exact: (values_p x Logic.I).
have p_K : support p `<=` K.
  apply: (proj2 (smooth_function_compact_support_iff hE C (smooth_test_inclusion hE p))).
  by change (forall x, ~ K x -> value p x = 0); rewrite value_eq.
have constant_p := constant p (subset_trans p_K K_A).
have alpha_scale t : alpha t = alpha 1 * t.
  rewrite -{1}(mulr1 t).
  change (hom_as_linear alpha (t *: (1 : S)) = alpha 1 * t).
  by rewrite linearZ; change (t * alpha 1 = alpha 1 * t); rewrite mulrC.
have alpha_value : (fun x => alpha (value p x)) = (fun x => alpha 1 * phi x).
  by apply: funext=> x; rewrite value_eq alpha_scale.
rewrite alpha_value in constant_p.
have same_value := measure_integral_unique constant_p
  (real_total_integral_scale (euclidean_lebesgue_is_measure R k) (alpha 1) integral_phi).
have h := represents p.
by rewrite value_eq same_value in h.
Qed.

End FlatLayerDistributionConstancy.
