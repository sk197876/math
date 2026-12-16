(** Kolasiński, Lemma 9.22, eq:ks-est. Split the squared
    norm of the matching-distance differential into the
    good base and its complement. On the complement the
    Lipschitz bound controls the same weak differential. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralComparison
  MeasureSubsetIntegral MeasureSubsetConstantIntegral MeasureRestriction RestrictedIntegralIdentity
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension ExtendedRealOrderTopology
  SummableRealFunctionUP SummableRealArithmetic RealTotalCharacteristicBounds TotalScalarLpUP TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP FiniteLpLowerLimitFiniteness ExtendedPositivePower RealPower RealPowerContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingGradientIntegral.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Variables (D E : set X) (g : X -> R).
Local Notation rho := (measure_restrict mu D).
Local Notation power := (fun x => (g x)^+2).
Local Notation integral K f a := (is_measure_subset_integral mu K (real_total_integrand f) a%:E).
Local Notation norm := (finite_total_scalar_lp_norm rho (2:R)%:E g).

Theorem mk2_9_22_matching_gradient_integral_almost (a b L : R) :
  is_measure mu -> measure_measurable mu D -> measure_measurable mu E -> E `<=` D ->
  0 <= a -> 0 <= b -> 0 <= L -> mu (D `\` E) = b%:E ->
  total_scalar_lp rho (2:R)%:E g -> (forall x, 0 <= g x) ->
  integral E power a -> measure_almost_everywhere_on mu (D `\` E) [set x | g x <= L] ->
  norm <= Num.sqrt a + L*Num.sqrt b.
Proof.
move=> measure_mu measured_D measured_E inside a0 b0 L0 volume summable g0 good bound_bad.
have measure_rho := measure_restrict_is_measure measure_mu D.
have norm0 := function_seminorm_nonnegative (@finite_total_scalar_lp_norm_laws R X rho measure_rho (2:R)%:E) summable.
have square := @nonnegative_total_lp_power_integral R X rho measure_rho 2 g summable g0.
rewrite real_power_two // in square.
have whole : integral D power (norm^+2).
  apply: (@restricted_integral_zero_extension_iff R X mu measure_mu D _ _ measured_D).1.
  apply: (measure_integral_graph_equivalent _ square)=> x z.
  change ((real_power (g x) 2)%:E = z <-> partial_function_graph (real_total_integrand power) x z).
  by rewrite real_power_two // real_total_integrand_graph.
pose bad := (D `\` E).
have measured_bad := measure_measurable_difference measure_mu measured_D measured_E.
have bad_value := @measure_nonnegative_constant_subset_integral R X mu bad (L^+2)%:E measure_mu measured_bad
  ltac:(by rewrite lee_fin sqr_ge0).
rewrite volume -EFinM in bad_value.
pose cutoff (C : set X) (f : X -> R) x := if `[< C x >] then f x else 0.
have integral_cut (C : set X) (f : X -> R) w :
  integral C f w -> is_measure_integral mu (real_total_integrand (cutoff C f)) w%:E.
  move=> value; apply: (measure_integral_graph_equivalent _ value)=> x z.
  rewrite partial_function_zero_extension_graph !real_total_integrand_graph /cutoff.
  by case: (pselect (C x))=> Cx; [rewrite (asboolT Cx); intuition|rewrite (asboolF Cx); intuition].
have whole_cut := integral_cut D power _ whole.
have good_cut := integral_cut E power a good.
have bad_cut : is_measure_integral mu (real_total_integrand (cutoff bad (fun _ => L^+2))) (L^+2*b)%:E.
  apply: (measure_integral_graph_equivalent _ bad_value)=> x z.
  rewrite partial_function_zero_extension_graph real_total_integrand_graph /cutoff.
  by case: (pselect (bad x))=> Bx; [rewrite (asboolT Bx); intuition|rewrite (asboolF Bx); intuition].
have majorant := @real_total_integral_add R X mu measure_mu _ _ a (L^+2*b) good_cut bad_cut.
have pointwise x (bound_at : bad x -> g x <= L) :
    cutoff D power x <= cutoff E power x+cutoff bad (fun _ => L^+2) x.
  case: (pselect (E x))=> Ex.
  - have Dx := inside x Ex.
    have nBx : ~ bad x by move=> [_ noE]; exact: noE Ex.
    by rewrite /cutoff (asboolT Ex) (asboolT Dx) (asboolF nBx) addr0.
  case: (pselect (D x))=> Dx.
  - have Bx : bad x := conj Dx Ex.
    rewrite /cutoff (asboolT Dx) (asboolF Ex) (asboolT Bx) add0r.
    exact: (@lerXn2r R 2 _ _ (g0 x) L0 (bound_at Bx)).
  have nBx : ~ bad x by move=> [inD _]; exact: Dx inD.
  by rewrite /cutoff (asboolF Ex) (asboolF Dx) (asboolF nBx) addr0.
have cap : norm^+2 <= a+L^+2*b.
  rewrite -lee_fin; apply: (@measure_integral_monotone R X mu measure_mu _ _ _ _ whole_cut majorant).
  have local := (@measure_almost_everywhere_on_implication R X mu bad [set x | g x <= L]).1 bound_bad.
  apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _ local)=> x order.
  exists (cutoff D power x)%:E, (cutoff E power x+cutoff bad (fun _ => L^+2) x)%:E.
  by rewrite !real_total_integrand_graph lee_fin; split; [|split; last exact: pointwise x order].
have b_root0 := sqrtr_ge0 b.
have root0 := addr_ge0 (sqrtr_ge0 a) (mulr_ge0 L0 b_root0).
rewrite -(@ler_pXn2r R 2%N isT _ _ norm0 root0).
apply: le_trans cap _.
have expand : (Num.sqrt a+L*Num.sqrt b)^+2 =
    Num.sqrt a^+2+L^+2*Num.sqrt b^+2+2*Num.sqrt a*(L*Num.sqrt b) by ring.
rewrite expand !sqr_sqrtr // lerDl.
by rewrite !mulr_ge0 ?sqrtr_ge0 ?ler0n.
Qed.

Theorem mk2_9_22_matching_gradient_integral (a b L : R) :
  is_measure mu -> measure_measurable mu D -> measure_measurable mu E -> E `<=` D ->
  0 <= a -> 0 <= b -> 0 <= L -> mu (D `\` E) = b%:E ->
  total_scalar_lp rho (2:R)%:E g -> (forall x, 0 <= g x) ->
  integral E power a -> (forall x, (D `\` E) x -> g x <= L) ->
  norm <= Num.sqrt a + L*Num.sqrt b.
Proof.
move=> measure_mu measured_D measured_E inside a0 b0 L0 volume summable g0 good bound_bad.
apply: (@mk2_9_22_matching_gradient_integral_almost a b L measure_mu measured_D measured_E inside
  a0 b0 L0 volume summable g0 good).
apply: (@measure_almost_everywhere_on_implication R X mu (D `\` E) [set x | g x <= L]).2.
apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _ (measure_almost_everywhere_true measure_mu)).
by move=> x _ bad; exact: (@bound_bad x bad).
Qed.

End DecayMatchingGradientIntegral.
