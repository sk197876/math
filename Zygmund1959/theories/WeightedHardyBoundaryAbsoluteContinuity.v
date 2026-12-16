(** Zygmund (1959), volume I, Chapter I, (9.16).
    The weighted boundary expression is absolutely continuous on
    finite positive intervals, so the actual derivative integrates
    to the endpoint difference. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring lra.
From Federer Require Import Hom RealNormUP NormHigherCurveDerivativeUP NormDifferentialConvexBound
  RealPower RealPowerContinuity RealCurveDerivativeUP RealCurvePolynomialDerivatives
  RealAbsoluteContinuityUP AbsoluteContinuityFiniteVariation FiniteIntervalVariationLocalization
  OrderedIntervalFamilyUP LipschitzIntervalRetraction.
From Zygmund1959 Require Import WeightedHardyBoundaryDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyBoundaryAbsoluteContinuity.
Variable R : realType.

Lemma zygmund_I_9_16_segment_derivative_bound (f : R -> R) (a b M : R) :
  0 <= M -> (forall t, a <= t -> t <= b -> exists c, has_real_curve_derivative f t c /\ `|c| <= M) ->
  forall x y, a <= x -> x <= b -> a <= y -> y <= b -> `|f x-f y| <= M*`|x-y|.
Proof.
move=> M0 derivative x y ax xb ay yb.
pose S := fun t : R^o => a <= t /\ t <= b.
apply: (@norm_differential_convex_bound R R^o R^o (fun t => `|t|) (fun t => `|t|)
  (@scalar_absolute_value_norm R) (@scalar_absolute_value_norm R) setT S f M _ M0 _ x y (conj ax xb) (conj ay yb)).
- move=> u v [au ub] [av vb] t t0 t1.
  change (a <= (1-t)*u+t*v /\ (1-t)*u+t*v <= b).
  split; nra.
move=> t [a_t tb]; have [c [actual cap]] := derivative t a_t tb.
exists (@scalar_coefficient_linear_map R R^o c); split; first exact: real_curve_derivative_full_differential actual.
move=> v; change (`|v*c| <= M*`|v|).
by rewrite normrM [leLHS]mulrC; exact: (@ler_wpM2r R `|v| (normr_ge0 _) _ _ cap).
Qed.

Lemma zygmund_I_9_16_negative_power_decreases (p a t : R) :
  p < 0 -> 0 < a -> a <= t -> real_power t p <= real_power a p.
Proof.
move=> p0 a0 at_le.
have t0 := lt_le_trans a0 at_le.
have opp0 : 0 < -p by rewrite oppr_gt0.
have values := @real_power_monotone R a t (-p) (ltW a0) at_le opp0.
have A0 := @real_power_strictly_positive R a (-p) a0.
have T0 := @real_power_strictly_positive R t (-p) t0.
have power x : 0 < x -> real_power x p=(real_power x (-p))^-1.
  by move=> x0; rewrite -{1}(opprK p) (@real_power_negative_exponent R x (-p) x0).
by rewrite (power t t0) (power a a0) (@lef_pV2 R _ _ T0 A0).
Qed.

Theorem zygmund_I_9_16_boundary_product_absolutely_continuous (r s a b : R) (F : R -> R) :
  1 < r -> s < r-1 -> 0 < a -> a <= b ->
  is_absolutely_continuous_real_curve F a b ->
  is_absolutely_continuous_real_curve (fun t => real_power t (s-r+1)*real_power (Num.max 0 (F t)) r) a b.
Proof.
move=> r1 s_max a0 ab ac_F.
have p_negative : s-r+1 < 0 by lra.
have p'negative : s-r+1-1 < 0 by lra.
have exponent_pos : 0 < r-1 by rewrite subr_gt0.
have [M [M0 bound_F]] := @finite_interval_curve_value_bound R F a b ab
  (@real_absolute_continuity_finite_variation R F a b ab ac_F).
pose p := (s-r+1).
pose w t := real_power t p.
pose g t := real_power (Num.max 0 t) r.
pose Lw := `|p|*real_power a (p-1).
pose Lg := r*real_power M (r-1).
have Lw0 : 0 <= Lw := mulr_ge0 (normr_ge0 _) (real_power_nonnegative _ _).
have Lg0 : 0 <= Lg := mulr_ge0 (ltW (lt_trans ltr01 r1)) (real_power_nonnegative _ _).
have w_lip := @zygmund_I_9_16_segment_derivative_bound w a b Lw Lw0.
have w_diff t : a <= t -> t <= b -> exists c, has_real_curve_derivative w t c /\ `|c| <= Lw.
  move=> a_t _.
  exists (p*real_power t (p-1)); split.
  - exact: (@zygmund_I_9_16_positive_base_power_derivative R p t (lt_le_trans a0 a_t)).
  rewrite normrM (ger0_norm (real_power_nonnegative _ _)).
  exact: (@ler_wpM2l R `|p| (normr_ge0 p) _ _ (zygmund_I_9_16_negative_power_decreases p'negative a0 a_t)).
have g_diff t : 0 <= t -> t <= M -> exists c, has_real_curve_derivative g t c /\ `|c| <= Lg.
  move=> t0 tM; exists (r*real_power t (r-1)); split; first exact: (@zygmund_I_9_16_nonnegative_power_derivative R r t r1 t0).
  have r0 := ltW (lt_trans ltr01 r1).
  rewrite normrM (ger0_norm r0) (ger0_norm (real_power_nonnegative _ _)).
  exact: (@ler_wpM2l R r r0 _ _ (@real_power_monotone R t M (r-1) t0 tM exponent_pos)).
have g_lip := @zygmund_I_9_16_segment_derivative_bound g 0 M Lg Lg0 g_diff.
pose Fp t := Num.max 0 (F t).
have Fp0 t : 0 <= Fp t by rewrite /Fp le_max lexx.
have FpM t : a <= t -> t <= b -> Fp t <= M.
  move=> a_t tb; rewrite /Fp ge_max M0; exact: le_trans (ler_norm _) (bound_F t a_t tb).
have Fp_lip u v : `|Fp v-Fp u| <= `|F v-F u|.
  exact: scalar_maximum_left_nonexpanding.
pose Cw := (w a)*Lg.
pose Cg := (real_power M r)*Lw.
have Cw0 : 0 <= Cw := mulr_ge0 (real_power_nonnegative _ _) Lg0.
have Cg0 : 0 <= Cg := mulr_ge0 (real_power_nonnegative _ _) Lw0.
have cell u v : a <= u -> u < v -> v <= b ->
    `|w v*g (Fp v)-w u*g (Fp u)| <= Cw*`|F v-F u|+Cg*(v-u).
  move=> au uv vb.
  have ub := le_trans (ltW uv) vb; have av := le_trans au (ltW uv).
  have w_size : `|w v| <= w a.
    by rewrite (ger0_norm (real_power_nonnegative _ _)); exact: zygmund_I_9_16_negative_power_decreases p_negative a0 av.
  have g_size : `|g (Fp u)| <= real_power M r.
    rewrite /g (max_idPr (Fp0 u)) (ger0_norm (real_power_nonnegative _ _)).
    exact: real_power_monotone (Fp0 u) (FpM u au ub) (lt_trans ltr01 r1).
  have f_difference := le_trans (g_lip (Fp v) (Fp u) (Fp0 v) (FpM v av vb) (Fp0 u) (FpM u au ub))
    (ler_wpM2l Lg0 (Fp_lip u v)).
  have w_difference := w_lip w_diff v u av vb au ub.
  have length0 : 0 <= v-u by rewrite subr_ge0 ltW.
  rewrite (ger0_norm length0) in w_difference.
  have split : w v*g (Fp v)-w u*g (Fp u)=
      w v*(g (Fp v)-g (Fp u))+(w v-w u)*g (Fp u) by ring.
  rewrite split; apply: le_trans (ler_normD _ _) _; rewrite !normrM /Cw /Cg.
  apply: lerD.
  - rewrite -mulrA; exact: ler_pM (normr_ge0 _) (normr_ge0 _) w_size f_difference.
  rewrite [leLHS]mulrC -[leRHS]mulrA.
  exact: ler_pM (normr_ge0 _) (normr_ge0 _) g_size w_difference.
move=> e e0.
have Cw1 : 0 < Cw+1 by lra.
have Cg1 : 0 < Cg+1 by lra.
pose ew := e/(2*(Cw+1)).
pose eg := e/(2*(Cg+1)).
have ew0 : 0 < ew by rewrite /ew divr_gt0 ?mulr_gt0 ?ltr0n.
have eg0 : 0 < eg by rewrite /eg divr_gt0 ?mulr_gt0 ?ltr0n.
have [d [d0 small]] := ac_F ew ew0.
exists (Num.min d eg); split; first by rewrite lt_min d0 eg0.
move=> intervals family length.
have min_d : Num.min d eg <= d by rewrite ge_min lexx.
have min_e : Num.min d eg <= eg by rewrite ge_min lexx ?orbT.
have d_length := le_trans length min_d.
have e_length := le_trans length min_e.
have summed : real_interval_family_increment_sum (fun t => w t*g (Fp t)) intervals <=
    Cw*real_interval_family_increment_sum F intervals+Cg*real_interval_family_length intervals.
  rewrite /real_interval_family_increment_sum /real_interval_family_length !big_distrr /= -big_split !big_seq.
  apply: ler_sum=> [[u v]] inside; have [au [uv vb]] := ordered_real_interval_family_cell_bounds family inside.
  exact: cell u v au uv vb.
have scaled c : 0 <= c -> c*(e/(2*(c+1))) <= e/2.
  move=> c0; have c1 : 0 < c+1 by lra.
  rewrite mulrA ler_pdivrMr ?mulr_gt0 ?ltr0n // [leRHS]mulrA divfK ?pnatr_eq0 //.
  nra.
have Cw_small : Cw*ew <= e/2 := scaled Cw Cw0.
have Cg_small : Cg*eg <= e/2 := scaled Cg Cg0.
have first := le_trans (@ler_wpM2l R Cw Cw0 _ _ (small intervals family d_length)) Cw_small.
have second := le_trans (@ler_wpM2l R Cg Cg0 _ _ e_length) Cg_small.
have joined := le_trans summed (lerD first second).
have curve_eq : (fun t => w t*g (Fp t)) =
    (fun t => real_power t (s-r+1)*real_power (Num.max 0 (F t)) r).
  by apply: funext=> t; rewrite /g (max_idPr (Fp0 t)).
by rewrite curve_eq -(splitr e) in joined.
Qed.

End WeightedHardyBoundaryAbsoluteContinuity.
