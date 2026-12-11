(** Allard (1972), proof of 5.1(1), pp. 443–445.
    A test carried by the region of agreement of two Radon
    measures has the same integral for either measure.
    The region may be the Borel half-open annulus. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureSubsetIntegral RestrictedIntegralIdentity ExtendedRealOrderTopology PartialFunctionUP PartialZeroExtension SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardLocalIntegralAgreement.
Variables (R : realType) (X : choiceType).
Variables (A : set X) (f : X -> R).

Lemma allard_integral_on_support (rho : set X -> \bar R) :
  is_measure rho -> measure_measurable rho A -> (forall x, ~ A x -> f x = 0) ->
  forall a, is_measure_integral rho (real_total_integrand f) a <->
    is_measure_integral (measure_restrict rho A) (real_total_integrand f) a.
Proof.
move=> measure_rho measurable_A supported a.
pose g := real_total_integrand f.
pose zero := partial_function_zero_extension 0%E A g.
have graph x u : partial_function_graph g x u <-> partial_function_graph zero x u.
  case: (pselect (A x))=> in_A.
  - exact: iff_sym (@partial_function_zero_extension_on X (extended_real_line R) 0 A g x u in_A).
  - by rewrite /zero (@partial_function_zero_extension_off X (extended_real_line R) 0 A g x u in_A)
      /g real_total_integrand_graph (supported x in_A).
have local := @restricted_integral_zero_extension_iff R X rho measure_rho A g a measurable_A.
split.
- by move=> h; exact: local.2 (measure_integral_graph_equivalent graph h).
- by move=> h; exact: measure_integral_graph_equivalent (fun x u => iff_sym (graph x u)) (local.1 h).
Qed.

Theorem allard_local_integral_agreement (mu nu : set X -> \bar R) :
  is_measure mu -> is_measure nu -> measure_measurable mu A -> measure_measurable nu A ->
  (forall B, B `<=` A -> mu B = nu B) -> (forall x, ~ A x -> f x = 0) ->
  forall a, is_measure_integral mu (real_total_integrand f) a <->
    is_measure_integral nu (real_total_integrand f) a.
Proof.
move=> measure_mu measure_nu measurable_mu measurable_nu agree supported a.
have same : measure_restrict mu A = measure_restrict nu A.
  by apply: funext=> B; apply: agree=> x [hx _].
rewrite (allard_integral_on_support measure_mu measurable_mu supported a)
  (allard_integral_on_support measure_nu measurable_nu supported a) same.
reflexivity.
Qed.

End AllardLocalIntegralAgreement.
