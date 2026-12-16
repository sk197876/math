(** Kolasiński, Lemma 10.13(1). The averaged square height
    bound implies vanishing bad-height densities at every real
    order strictly below k+1. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralGraphEquivalence RestrictedIntegralIdentity NonnegativeIntegralSetBound
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP RealPower RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerPositiveBaseIterate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicBadHeight.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Variables (A : R -> set X) (d : X -> R).
Variables (m k : nat) (C rho : R).
Local Notation q := (m+2*k.+1)%N.
Local Notation excess r t := (A r `&` [set z | (t < d z)%R]).

Theorem mk2_10_13_comparison_bad_height_decay (beta lambda epsilon : R) :
  is_measure mu -> 0 < rho -> 0 <= C -> 0 < lambda -> 0 < epsilon -> beta < k.+1%:R ->
  (forall z, 0 <= d z) ->
  (forall r, 0 < r < rho -> measure_measurable mu (A r) /\ exists w : R,
    is_measure_subset_integral mu (A r) (real_total_integrand (fun z => (d z)^+2)) w%:E /\
    w <= C*r^+q) ->
  exists delta, 0 < delta /\ forall r, 0 < r < delta ->
    (mu (excess r (lambda*real_power r beta)) <= (epsilon*r^+m)%:E)%E.
Proof.
move=> measure_mu rho0 C0 lambda0 epsilon0 beta_lt d0 averaged.
pose gap := 2*(k.+1%:R-beta).
have gap0 : 0 < gap by rewrite /gap mulr_gt0 ?ltr0n ?subr_gt0.
have C1 : 0 < C+1 by lra.
pose e := epsilon*lambda^+2/(C+1).
have e0 : 0 < e by rewrite /e divr_gt0 ?mulr_gt0 ?exprn_gt0.
have [s s0 small] := @real_power_local_bound R 0 gap e (lexx 0) gap0 e0.
exists (Num.min rho s); split; first by rewrite lt_min rho0 s0.
move=> r /andP[r0 small_r].
have /andP[r_rho r_s] : (r < rho) && (r < s) by move: small_r; rewrite lt_min.
have r_range : 0 < r < rho by rewrite r0 r_rho.
have [measured [w [I_w w_upper]]] := averaged r r_range.
pose nu := measure_restrict mu (A r).
have measure_nu := measure_restrict_is_measure measure_mu (A r).
pose integrand z : \bar R := ((d z)^+2)%:E.
have I : is_measure_integral nu (partial_function_total integrand) w%:E.
  have local := (@restricted_integral_zero_extension_iff R X mu measure_mu (A r) _ _ measured).2 I_w.
  apply: (@measure_integral_graph_equivalent R X nu _ _ _ _ local)=> z y.
  by rewrite real_total_integrand_graph.
pose t := lambda*real_power r beta.
have t0 : 0 < t := mulr_gt0 lambda0 (@real_power_strictly_positive R r beta r0).
have on_excess z : excess r t z -> ((t^+2)%:E <= integrand z)%E.
  move=> [_ high]; rewrite /integrand lee_fin.
  exact: (@lerXn2r R 2 _ _ (ltW t0) (d0 z) (ltW high)).
have integrand0 z : (0 <= integrand z)%E by rewrite /integrand lee_fin sqr_ge0.
have chebyshev := @nonnegative_integral_arbitrary_set_bound R X nu measure_nu integrand (excess r t)
  (t^+2) w%:E integrand0 (exprn_gt0 2 t0) on_excess I.
have same : nu (excess r t) = mu (excess r t).
  rewrite /nu /measure_restrict; congr (mu _).
  by apply/seteqP; split=> z; [case|move=> [Az high]; split; [|split]].
rewrite same in chebyshev.
have gap_small : real_power r gap <= e.
  have r_norm : `|0-r| < s by rewrite sub0r normrN (ger0_norm (ltW r0)).
  have h := small r (ltW r0) r_norm.
  rewrite real_power_zero_base ?gt_eqF // sub0r normrN (ger0_norm (real_power_nonnegative r gap)) in h.
  exact: ltW h.
have gap_coeff : C*real_power r gap <= epsilon*lambda^+2.
  have h := @ler_wpM2l R C C0 _ _ gap_small.
  apply: le_trans h _.
  have C_le : C <= C+1 by rewrite lerDl.
  have h' := @ler_wpM2r R e (ltW e0) _ _ C_le.
  have cancel : (C+1)*e = epsilon*lambda^+2.
    by rewrite /e mulrC divfK ?lt0r_neq0.
  by rewrite cancel in h'.
have t_square : t^+2 = lambda^+2*real_power r (2*beta).
  rewrite /t exprMn -[X in _*X = _]real_power_natural_exponent ?real_power_nonnegative //.
  by rewrite real_power_positive_base_iterate // [beta*2]mulrC.
have radius_power : r^+q = real_power r gap*(real_power r (2*beta)*r^+m).
  have eq_exp : (q%:R : R) = gap+(2*beta+m%:R).
    by rewrite /gap natrD natrM; ring.
  by rewrite -[LHS]real_power_natural_exponent ?ltW // eq_exp !real_power_add_exponents_positive // real_power_natural_exponent ?ltW.
have regroup : C*r^+q = (C*real_power r gap)*(real_power r (2*beta)*r^+m) by rewrite radius_power; ring.
have upper : C*r^+q <= t^+2*(epsilon*r^+m).
  have factor0 := mulr_ge0 (real_power_nonnegative r (2*beta)) (exprn_ge0 m (ltW r0)).
  have h := @ler_wpM2r R (real_power r (2*beta)*r^+m) factor0 _ _ gap_coeff.
  have same_value : (epsilon*lambda^+2)*(real_power r (2*beta)*r^+m) = t^+2*(epsilon*r^+m).
    rewrite t_square; ring.
  by rewrite regroup; rewrite same_value in h.
have bound : ((t^+2)%:E * mu (excess r t) <= (t^+2)%:E * (epsilon*r^+m)%:E)%E.
  apply: le_trans chebyshev _.
  by rewrite -EFinM lee_fin; exact: le_trans w_upper upper.
have positive : (0 < (t^+2)%:E)%E by rewrite lte_fin exprn_gt0.
have finite : (t^+2)%:E \is a fin_num by [].
by rewrite (lee_pmul2l finite positive) in bound.
Qed.

End ComparisonDyadicBadHeight.
