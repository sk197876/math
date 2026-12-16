(** O'Neil (1963), Corollary 1.6, p. 134.
    The integration-by-parts identity on a finite positive interval
    for the product of the two decreasing averages. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal set_interval ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureSubsetIntegral PartialFunctionUP PartialZeroExtension SummableRealFunctionUP
  LebesgueScalarMeasure RealAbsoluteContinuityUP RealCurveDerivativeUP RealCurveDerivativeIntegrands
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve LocalRealDerivativeAgreement
  LipschitzIntervalRetraction LipschitzRealAbsoluteContinuity StieltjesSubstitution.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageMonotone
  RearrangedPositiveDensity RearrangedPrimitive RearrangedAverageLipschitz.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedAveragesIntegrationByParts.
Variables (R : realType) (X Y : choiceType) (mu : set X -> \bar R) (nu : set Y -> \bar R).
Variables (f : X -> R) (g : Y -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation A := (@oneil_1_2_rearranged_average R X mu f).
Local Notation B := (@oneil_1_2_rearranged_average R Y nu g).
Local Notation F t := (fine (A t)).
Local Notation G t := (fine (B t)).
Local Notation fstar t := (fine (@oneil_1_5_positive_rearranged_density R X mu f t)).
Local Notation gstar t := (fine (@oneil_1_5_positive_rearranged_density R Y nu g t)).
Local Notation H t := (t*(F t*G t)).
Local Notation D t := (F t*gstar t-(F t-fstar t)*G t).

Theorem oneil_1_6_rearranged_averages_integration_by_parts (a b : R) :
  is_measure mu -> is_measure nu ->
  (forall v, measure_measurable mu [set x | v < `|f x|]) ->
  (forall v, measure_measurable nu [set y | v < `|g y|]) ->
  0 < a -> a < b -> (A a < +oo)%E -> (B a < +oo)%E ->
  is_measure_subset_integral L (`[a,b]%classic) (real_total_integrand (fun t => D t)) (H b-H a)%:E.
Proof.
move=> measure_mu measure_nu levels_f levels_g a0 ab finite_A finite_B.
have a_b := ltW ab.
have b0 := lt_trans a0 ab.
have [f_finite _] := @oneil_1_2_finite_average_and_density R X mu f a measure_mu levels_f a0 finite_A.
have [g_finite _] := @oneil_1_2_finite_average_and_density R Y nu g a measure_nu levels_g a0 finite_B.
have f_b : (A b < +oo)%E by rewrite -(fineK (f_finite b b0)) ltry.
have g_b : (B b < +oo)%E by rewrite -(fineK (g_finite b b0)) ltry.
have [F_lip _] := @oneil_1_6_rearranged_average_local_lipschitz R X mu f a b measure_mu levels_f a0 a_b f_b.
have [G_lip _] := @oneil_1_6_rearranged_average_local_lipschitz R Y nu g a b measure_nu levels_g a0 a_b g_b.
have F0 t : 0 < t -> 0 <= F t.
  move=> t0; apply: fine_ge0; exact: le_trans (@oneil_1_2_rearrangement_nonnegative R X mu f t)
    (@oneil_1_2_rearrangement_below_average R X mu f t t0).
have G0 t : 0 < t -> 0 <= G t.
  move=> t0; apply: fine_ge0; exact: le_trans (@oneil_1_2_rearrangement_nonnegative R Y nu g t)
    (@oneil_1_2_rearrangement_below_average R Y nu g t t0).
have F_bound t : a <= t -> `|F t| <= F a.
  move=> a_t; have t0 := lt_le_trans a0 a_t; rewrite (ger0_norm (F0 t t0)).
  by have h := @oneil_1_2_rearranged_average_antitone R X mu f a t measure_mu levels_f a0 a_t;
    rewrite -(fineK (f_finite a a0)) -(fineK (f_finite t t0)) lee_fin in h.
have G_bound t : a <= t -> `|G t| <= G a.
  move=> a_t; have t0 := lt_le_trans a0 a_t; rewrite (ger0_norm (G0 t t0)).
  by have h := @oneil_1_2_rearranged_average_antitone R Y nu g a t measure_nu levels_g a0 a_t;
    rewrite -(fineK (g_finite a a0)) -(fineK (g_finite t t0)) lee_fin in h.
pose K := (F a/a)*G a+F a*(G a/a).
pose J := b*K+F a*G a.
have Fa0 := F0 a a0.
have Ga0 := G0 a a0.
have K0 : 0 <= K.
  exact: addr_ge0 (mulr_ge0 (divr_ge0 Fa0 (ltW a0)) Ga0) (mulr_ge0 Fa0 (divr_ge0 Ga0 (ltW a0))).
have J0 : 0 <= J := addr_ge0 (mulr_ge0 (ltW b0) K0) (mulr_ge0 Fa0 Ga0).
have product u v : a <= u <= b -> a <= v <= b -> `|F u*G u-F v*G v| <= K*`|u-v|.
  move=> uI vI.
  have split : F u*G u-F v*G v=(F u-F v)*G u+F v*(G u-G v) by ring.
  rewrite split; apply: le_trans (ler_normD _ _) _; rewrite !normrM /K mulrDl.
  apply: lerD.
  - rewrite -mulrAC; exact: ler_pM (normr_ge0 _) (normr_ge0 _) (F_lip u v uI vI) (G_bound u (andP uI).1).
  rewrite -mulrA; exact: ler_pM (normr_ge0 _) (normr_ge0 _) (F_bound v (andP vI).1) (G_lip u v uI vI).
have lip u v : a <= u <= b -> a <= v <= b -> `|H u-H v| <= J*`|u-v|.
  move=> uI vI.
  have split : H u-H v=u*(F u*G u-F v*G v)+(u-v)*(F v*G v) by ring.
  have u_b : `|u| <= b by rewrite ger0_norm ?(andP uI).2 //; exact: le_trans (ltW a0) (andP uI).1.
  have v_bound : `|F v|*`|G v| <= F a*G a.
    exact: ler_pM (normr_ge0 _) (normr_ge0 _) (F_bound v (andP vI).1) (G_bound v (andP vI).1).
  rewrite split; apply: le_trans (ler_normD _ _) _; rewrite !normrM /J mulrDl.
  apply: lerD.
  - rewrite -mulrA; exact: ler_pM (normr_ge0 _) (normr_ge0 _) u_b (product u v uI vI).
  rewrite [leLHS]mulrC; exact: (@ler_wpM2r R `|u-v| (normr_ge0 _) _ _ v_bound).
pose retract := @segment_retraction R a b.
pose P := fun t => H (retract t).
have agree t : a <= t -> t <= b -> H t = P t.
  by move=> a_t tb; rewrite /P /retract (segment_retraction_id (introT andP (conj a_t tb))).
have global_lip u v : `|P u-P v| <= J*`|u-v|.
  exact: le_trans (lip _ _ (@segment_retraction_bounds R a b u a_b) (@segment_retraction_bounds R a b v a_b))
    (ler_wpM2l J0 (@segment_retraction_nonexpanding R a b u v)).
have integral := @lipschitz_real_derivative_integral_increment R P J a b J0 global_lip ab b a_b (lexx b).
rewrite -(agree b a_b (lexx b)) -(agree a (lexx a) a_b) in integral.
apply: (@measure_integral_almost_equal R R L LM _ _ _ integral).
have diff_F := @oneil_1_6_rearranged_average_derivative R X mu f b measure_mu levels_f b0 f_b.
have diff_G := @oneil_1_6_rearranged_average_derivative R Y nu g b measure_nu levels_g b0 g_b.
pose endpoints := [set a] `|` [set b].
have null_endpoints : L endpoints=0%E := measure_null_union LM (lebesgue_scalar_singleton a) (lebesgue_scalar_singleton b).
have away : measure_almost_everywhere L (~` endpoints) by rewrite /measure_almost_everywhere setCK.
have derivative_data := measure_almost_everywhere_and LM
  (measure_almost_everywhere_and LM ((measure_almost_everywhere_on_implication _ _ _).1 diff_F)
    ((measure_almost_everywhere_on_implication _ _ _).1 diff_G)) away.
apply: (measure_almost_everywhere_mono LM _ derivative_data)=> t [[dF dG] off].
case: (pselect ((`[a,b]%classic : set R) t))=> at_t.
- have [a_t tb] := andP (ltac:(by move: at_t; rewrite set_itvcc) : a <= t <= b).
  have at' : a < t by rewrite lt_neqAle eq_sym a_t andbT; apply/eqP=> eq; apply: off; left.
  have tb' : t < b by rewrite lt_neqAle tb andbT; apply/eqP=> eq; apply: off; right.
  have t0 := lt_trans a0 at'.
  have in_domain : (`[0,b]%classic : set R) t by rewrite set_itvcc; apply/andP; split; first exact: ltW.
  have dFG := real_curve_derivative_product (dF in_domain t0) (dG in_domain t0).
  have identity : has_real_curve_derivative (fun u : R => u) t 1.
    by have h := @scalar_slope_actual_derivative R 1 t; rewrite (funext (fun u => mul1r u)) in h.
  have dH := real_curve_derivative_product identity dFG.
  have algebra : 1*(F t*G t)+t*(t^-1*(fstar t-F t)*G t+F t*(t^-1*(gstar t-G t)))=D t.
    field; by rewrite (gt_eqF t0).
  rewrite algebra in dH.
  have dP := (@real_derivative_segment_interior_agreement R (fun u => H u) P a b t (D t) agree at' tb').1 dH.
  exists (D t)%:E; split; apply/(partial_function_zero_extension_on _ _ _ at_t).
  - apply/real_curve_derivative_integrand_graph; by exists (D t); split.
  by apply/real_total_integrand_graph.
exists 0%E; split; by apply/(partial_function_zero_extension_off _ _ _ at_t).
Qed.

End RearrangedAveragesIntegrationByParts.
