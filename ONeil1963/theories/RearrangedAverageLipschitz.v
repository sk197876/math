(** O'Neil (1963), Corollary 1.6, p. 134.
    On each compact positive interval the decreasing average
    is Lipschitz, so its derivative can be used in integration by parts. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal set_interval ring lra.
From Federer Require Import ExtendedRealOrderTopology MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralComparison MeasureSubsetIntegral PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci
  ZeroExtensionNonnegative RealAbsoluteContinuityUP RealAbsoluteContinuityAgreement
  LipschitzIntervalRetraction LipschitzRealAbsoluteContinuity StieltjesSubstitution LebesgueScalarMeasure.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageMonotone
  RearrangedPositiveDensity RearrangedPrimitive.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedAverageLipschitz.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation C t := (`[0,t]%classic : set R).
Local Notation avg := (@oneil_1_2_rearranged_average R X mu f).
Local Notation F t := (fine (avg t)).
Local Notation density := (@oneil_1_5_positive_rearranged_density R X mu f).
Local Notation D := (partial_function_total (fun t : R => (density t : extended_real_line R))).
Local Notation P t := (fine (measure_subset_upper_integral L (C t) D)).

Theorem oneil_1_6_rearranged_average_local_lipschitz (a b : R) :
  is_measure mu -> (forall c, measure_measurable mu [set x | c < `|f x|]) ->
  0 < a -> a <= b -> (avg b < +oo)%E ->
  (forall u v, a <= u <= b -> a <= v <= b -> `|F u-F v| <= (F a/a)*`|u-v|) /\
  is_absolutely_continuous_real_curve (fun u => F u) a b.
Proof.
move=> measure_mu levels a0 ab finite_b.
have b0 := lt_le_trans a0 ab.
have [values [average _]] := @oneil_1_2_rearranged_primitive R X mu f b measure_mu levels b0 finite_b.
have [finite _] := @oneil_1_2_finite_average_and_density R X mu f b measure_mu levels b0 finite_b.
have F0 u : 0 < u -> 0 <= F u.
  move=> u0; apply: fine_ge0.
  exact: le_trans (@oneil_1_2_rearrangement_nonnegative R X mu f u)
    (@oneil_1_2_rearrangement_below_average R X mu f u u0).
have decreasing u v : 0 < u -> u <= v -> F v <= F u.
  move=> u0 uv; have v0 := lt_le_trans u0 uv.
  by have h := @oneil_1_2_rearranged_average_antitone R X mu f u v measure_mu levels u0 uv;
    rewrite -(fineK (finite u u0)) -(fineK (finite v v0)) lee_fin in h.
have formula u : 0 < u -> u <= b -> u*F u = P u.
  move=> u0 ub; rewrite (average u u0 ub).
  by change (u*(u^-1*P u) = P u); rewrite mulrA mulfV ?gt_eqF // mul1r.
have positive_D : measure_almost_everywhere L (partial_extended_nonnegative_locus D).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> u _.
  exists (density u); split; first reflexivity.
  by rewrite /oneil_1_5_positive_rearranged_density; case: ifP=> _; [exact: oneil_1_2_rearrangement_nonnegative|exact: lexx].
have increasing u v : 0 <= u -> u <= v -> v <= b -> P u <= P v.
  move=> u0 uv vb.
  have nested : C u `<=` C v.
    by move=> x; rewrite !set_itvcc=> /andP[lower upper]; apply/andP; split; last exact: le_trans upper uv.
  have order := @nonnegative_zero_extension_subset_order R R L LM (C u) (C v) D nested positive_D.
  by have h := measure_integral_monotone LM (values u u0 (le_trans uv vb))
      (values v (le_trans u0 uv) vb) order; rewrite lee_fin in h.
have slope0 : 0 <= F a/a by rewrite divr_ge0 ?F0 ?ltW.
have one_direction u v : a <= u -> u <= v -> v <= b -> F u-F v <= (F a/a)*(v-u).
  move=> au uv vb.
  have u0 := lt_le_trans a0 au.
  have v0 := lt_le_trans u0 uv.
  have rise := increasing u v (ltW u0) uv vb.
  rewrite -(formula u u0 (le_trans uv vb)) -(formula v v0 vb) in rise.
  have first : (F u-F v)*v <= F u*(v-u).
    rewrite mulrBl mulrBr [F u*u]mulrC [F v*v]mulrC.
    exact: lerB (lexx _) rise.
  have below := decreasing a u a0 au.
  have diff0 : 0 <= v-u by rewrite subr_ge0.
  have inverse0 : 0 <= v^-1 by rewrite invr_ge0 ltW.
  have second := ler_wpM2r diff0 below.
  have inverse : v^-1 <= a^-1 by rewrite (@lef_pV2 R v a v0 a0); exact: le_trans au uv.
  have third := ler_wpM2l (mulr_ge0 (F0 a a0) diff0) inverse.
  have fourth := le_trans (ler_wpM2r inverse0 (le_trans first second)) third.
  rewrite -[leLHS]mulrA mulfV ?gt_eqF // mulr1 in fourth.
  by rewrite [leRHS]mulrAC in fourth.
have bound u v : a <= u <= b -> a <= v <= b -> `|F u-F v| <= (F a/a)*`|u-v|.
  move=> /andP[au ub] /andP[av vb]; case: (leP u v)=> uv.
  - have Fj : 0 <= F u-F v by rewrite subr_ge0; exact: decreasing u v (lt_le_trans a0 au) uv.
    have xj : 0 <= v-u by rewrite subr_ge0.
    rewrite (ger0_norm Fj) distrC (ger0_norm xj).
    exact: one_direction u v au uv vb.
  have Fj : 0 <= F v-F u by rewrite subr_ge0; exact: decreasing v u (lt_le_trans a0 av) (ltW uv).
  have xj : 0 <= u-v by rewrite subr_ge0 ltW.
  rewrite (distrC (F u) (F v)) (ger0_norm Fj) (ger0_norm xj).
  exact: one_direction v u av (ltW uv) ub.
split; first exact bound.
pose retract := @segment_retraction R a b.
have agree u : a <= u -> u <= b -> F u=F (retract u).
  by move=> au ub; rewrite /retract (segment_retraction_id (introT andP (conj au ub))).
apply: (real_absolute_continuity_agree agree).2.
apply: (@lipschitz_real_curve_absolutely_continuous R (fun u => F (retract u)) (F a/a) a b slope0)=> u v.
apply: le_trans (bound _ _ (@segment_retraction_bounds R a b u ab) (@segment_retraction_bounds R a b v ab)) _.
exact: (@ler_wpM2l R (F a/a) slope0 _ _ (@segment_retraction_nonexpanding R a b u v)).
Qed.

End RearrangedAverageLipschitz.
