(** Kolasiński, Lemma 10.13(1), eq:comparison-smooth:vertical.
    Combine the square height of the comparison graph, its uniform
    error from the limit polynomial, and the upper mass bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureSubsetIntegral
  MeasureSubsetConstantIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralComparison
  PartialFunctionUP PartialZeroExtension PartialExtendedOrderLoci RealSubsetIntegralGraph
  SummableRealFunctionUP SummableRealArithmetic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicHeight.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Variables (A B : set X) (h g : X -> R).
Variables (m k : nat) (s rho M C D v w mass : R).
Local Notation exponent := (m+2*k.+1)%N.
Local Notation uniform := (C*rho^+k.+1).
Local Notation I E f a := (is_measure_subset_integral mu E (real_total_integrand f) a%:E).

Theorem mk2_10_13_comparison_dyadic_height :
  is_measure mu -> measure_measurable mu B -> B `<=` A -> mu B = mass%:E ->
  0 < rho -> 0 < s -> s <= 8*rho -> 0 <= M -> 0 <= C -> 0 <= D ->
  mass <= D*rho^+m -> v <= M*s^+exponent ->
  (forall z, B z -> 0 <= h z /\ 0 <= g z <= h z+uniform) ->
  I A (fun z => (h z)^+2) v -> I B (fun z => (g z)^+2) w ->
  w <= (2*M*8^+exponent+2*C^+2*D)*rho^+exponent.
Proof.
move=> measure_mu measured_B inside mass_E rho0 s0 s_upper M0 C0 D0 mass_upper v_upper height I_h I_g.
pose F z := if pselect (A z) then (h z)^+2 else 0.
pose G z := if pselect (B z) then (g z)^+2 else 0.
pose K z := if pselect (B z) then uniform^+2 else 0.
have F_integral : is_measure_integral mu (real_total_integrand F) v%:E.
  apply: (@real_subset_integral_total R X mu A (fun z => (h z)^+2) F v%:E _ _).1 I_h;
    by move=> z hz; rewrite /F; case: pselect.
have G_integral : is_measure_integral mu (real_total_integrand G) w%:E.
  apply: (@real_subset_integral_total R X mu B (fun z => (g z)^+2) G w%:E _ _).1 I_g;
    by move=> z hz; rewrite /G; case: pselect.
have K_integral : is_measure_integral mu (real_total_integrand K) (uniform^+2*mass)%:E.
  have real_K : I B (fun _ => uniform^+2) (uniform^+2*mass).
    have c0 : (0 <= (uniform^+2)%:E)%E by rewrite lee_fin sqr_ge0.
    have characteristic := @measure_nonnegative_constant_subset_integral R X mu B (uniform^+2)%:E
      measure_mu measured_B c0.
    rewrite mass_E -EFinM in characteristic.
    apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ characteristic)=> z y.
    by rewrite !partial_function_zero_extension_graph real_total_integrand_graph.
  apply: (@real_subset_integral_total R X mu B (fun _ => uniform^+2) K _ _ _).1 real_K;
    by move=> z hz; rewrite /K; case: pselect.
have first := @real_total_integral_scale R X mu measure_mu _ _ 2 F_integral.
have second := @real_total_integral_scale R X mu measure_mu _ _ 2 K_integral.
have integral := @real_total_integral_add R X mu measure_mu _ _ _ _ first second.
have uniform0 : 0 <= uniform := mulr_ge0 C0 (exprn_ge0 _ (ltW rho0)).
have bound z : G z <= 2*F z+2*K z.
  rewrite /G /F /K; case: (pselect (B z))=> Bz.
  - case: (pselect (A z))=> Az; last by exfalso; exact: Az (inside z Bz).
    have [h0 /andP[g0 g_upper]] := height z Bz.
    have upper := @lerXn2r R 2 _ _ g0 (addr_ge0 h0 uniform0) g_upper.
    have sum_squares : (h z+uniform)^+2 <= 2*(h z)^+2+2*uniform^+2.
      have square : 0 <= (h z-uniform)^+2 := sqr_ge0 _.
      by nra.
    exact: le_trans upper sum_squares.
  rewrite mulr0 addr0; case: (pselect (A z))=> Az; last by rewrite mulr0.
  exact: mulr_ge0 (ler0n R 2) (sqr_ge0 _).
have compare := @measure_integral_monotone R X mu measure_mu _ _ _ _ G_integral integral.
have dominates : measure_almost_everywhere mu (partial_extended_le_locus (real_total_integrand G)
    (real_total_integrand (fun z => 2*F z+2*K z))).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu))=> z _.
  exists (G z)%:E, (2*F z+2*K z)%:E; split; first by rewrite real_total_integrand_graph.
  by split; [rewrite real_total_integrand_graph|rewrite lee_fin; exact: bound].
have combined := compare dominates.
rewrite lee_fin in combined.
have scale := @lerXn2r R exponent s (8*rho) (ltW s0) (mulr_ge0 (ler0n R 8) (ltW rho0)) s_upper.
have v_bound := le_trans v_upper (@ler_wpM2l R M M0 _ _ scale).
have w_bound := lerD (@ler_wpM2l R 2 (ler0n R 2) _ _ v_bound)
  (@ler_wpM2l R 2 (ler0n R 2) _ _ (@ler_wpM2l R (uniform^+2) (sqr_ge0 _) _ _ mass_upper)).
have rearrange : 2*(M*(8*rho)^+exponent)+2*(uniform^+2*(D*rho^+m)) =
    (2*M*8^+exponent+2*C^+2*D)*rho^+exponent.
  have compare_power : (8*rho)^+exponent = 8^+exponent*rho^+exponent by rewrite exprMn.
  have uniform_power : uniform^+2 = C^+2*rho^+(k.+1*2) by rewrite exprMn exprM.
  have small_power : rho^+exponent = rho^+m*rho^+(k.+1*2) by rewrite mulnC exprD.
  rewrite compare_power uniform_power small_power.
  ring.
by rewrite rearrange in w_bound; exact: le_trans combined w_bound.
Qed.

End ComparisonDyadicHeight.
