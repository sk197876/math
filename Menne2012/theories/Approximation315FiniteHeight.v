(** Menne (2010), proof of Lemma 3.15(6), pp. 396–398.
    Combine the norms over the full fibres and the two
    classes of balls. The step-function norm in (IV) is
    kept as a parameter until the balanced volume bound
    is substituted. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureFiniteClosure MeasurableFunctionUP RestrictedFunctionMeasurability CountablyMeasurableBasic
  CountablyMeasurableUP TotalScalarLpUP RealPower RealPowerExponentOrder RealNormUP NormMetric MeasureLpNorm.
From Menne2010 Require Import HeightLayerNorm HeightLayerRestrictions.
From Menne2012 Require Import Approximation315HeightConstants.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteHeight.
Variables (R : realType) (X Y : choiceType) (n Q : nat).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (measure_mu : is_measure mu) (measure_nu : is_measure nu).
Variables (H A J K : set X) (F : set Y).
Variables (d : X -> R) (g u : Y -> R) (p L : R).
Local Notation mu_on Z := (measure_restrict mu Z).
Local Notation nu_F := (measure_restrict nu F).
Local Notation Lp mu f := (total_scalar_lp_norm mu p%:E f).
Local Notation C := (((Q%:R : R)+1)*(12:R)^+n).
Local Notation meas Z mu f := (@is_measure_measurable_function R Z
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
  mu (total_scalar_function f)).

Theorem menne_3_15_finite_height_of_superlevels W :
  (0 < Q)%N -> 1 <= p -> 0 < L <= ((Q%:R : R)+1)^-1 ->
  (mu setT < +oo)%E -> (nu_F setT < +oo)%E -> measure_countably_measurable nu setT ->
  measure_measurable mu H -> measure_measurable mu A -> measure_measurable mu J -> measure_measurable mu K ->
  measure_almost_everywhere_on mu H ((A `|` J) `|` K) ->
  meas X mu d -> meas Y nu_F g -> meas Y nu u ->
  (forall x, 0 <= d x) -> (forall y, 0 <= g y) -> (forall y, 0 <= u y) ->
  (forall t : R, 0 < t ->
    (mu_on A [set x | (t < d x)%R] <= ((2*Q%:R : R)%:E) * nu_F [set y | (t < g y)%R])%E) ->
  (forall t : R, 0 < t ->
    (mu_on J [set x | (t < d x)%R] <= (2*C)%:E * nu_F [set y | (t < 2*g y)%R])%E) ->
  (forall t : R, 0 < t ->
    (mu_on K [set x | (t < d x)%R] <= C%:E * nu [set y | (t < (12*L)*u y)%R])%E) ->
  (Lp nu u <= W)%E ->
  (Lp (mu_on H) d <= ((12^+n.+1*Q%:R : R)%:E) * Lp nu_F g + ((12:R)^+n.+1)%:E * W)%E.
Proof.
move=> Q0 p1 /andP [L0 Lsmall] finite_mu finite_nu_F count_nu meas_H meas_A meas_J meas_K
  cover d_meas g_meas u_meas d0 g0 u0 full high low step_bound.
have count_mu := finite_measurable_set_countably_measurable (measure_measurable_whole measure_mu) finite_mu.
have count_part S : measure_countably_measurable (mu_on S) setT.
  apply: finite_measurable_set_countably_measurable.
  - exact: measure_measurable_whole (measure_restrict_is_measure measure_mu S).
  - rewrite /measure_restrict setIT; apply: le_lt_trans _ finite_mu.
    exact: (@measure_mono R X mu measure_mu S setT (fun _ _ => Logic.I)).
have measure_nu_F := measure_restrict_is_measure measure_nu F.
have count_nu_F := finite_measurable_set_countably_measurable
  (measure_measurable_whole measure_nu_F) finite_nu_F.
have part_meas S : meas X (mu_on S) d :=
  measurable_function_for_restricted_measure measure_mu S d_meas.
have Qr0 : 0 < (Q%:R : R) by rewrite ltr0n.
have C0 : 0 < C by rewrite mulr_gt0 ?addr_gt0 ?ltr01 ?exprn_gt0 ?ltr0n.
have C2 : 0 < 2*C by rewrite mulr_gt0 ?ltr0n.
have Q2 : 0 < 2*(Q%:R : R) by rewrite mulr_gt0 ?ltr0n.
have L12 : 0 < 12*L by rewrite mulr_gt0 ?ltr0n.
have scope_upper :=
  @menne_height_restricted_cover_norm R X mu measure_mu d p d_meas d0 p1 H (A `|` J) K count_mu
    meas_H (measure_measurable_union measure_mu meas_A meas_J) meas_K cover.
have cover_AJ : measure_almost_everywhere_on mu (A `|` J) (A `|` J).
  by rewrite /measure_almost_everywhere_on setDv measure_empty.
have cover_norm :=
  @menne_height_restricted_cover_norm R X mu measure_mu d p d_meas d0 p1 (A `|` J) A J count_mu
    (measure_measurable_union measure_mu meas_A meas_J) meas_A meas_J cover_AJ.
have compare_A := @menne_height_norm_of_superlevels R X Y (mu_on A) nu_F d g p (2*Q%:R) 1
  (measure_restrict_is_measure measure_mu A) measure_nu_F (count_part A) count_nu_F
  (part_meas A) g_meas d0 g0 p1 Q2 ltr01.
have compare_A_levels t : 0 < t ->
    (mu_on A [set x | (t < d x)%R] <= ((2*Q%:R : R)%:E) * nu_F [set y | (t < 1*g y)%R])%E.
  move=> t0; have -> : [set y | (t < 1*g y)%R] = [set y | (t < g y)%R].
    by apply/seteqP; split=> y /=; rewrite mul1r.
  exact: full t t0.
have estimate_A := compare_A compare_A_levels.
have estimate_J := @menne_height_norm_of_superlevels R X Y (mu_on J) nu_F d g p (2*C) 2
  (measure_restrict_is_measure measure_mu J) measure_nu_F (count_part J) count_nu_F
  (part_meas J) g_meas d0 g0 p1 C2 (ltr0n R 2) high.
have estimate_K := @menne_height_norm_of_superlevels R X Y (mu_on K) nu d u p C (12*L)
  (measure_restrict_is_measure measure_mu K) measure_nu (count_part K) count_nu
  (part_meas K) u_meas d0 u0 p1 C0 L12 low.
have inv_p1 : p^-1 <= 1 by rewrite invf_le1 ?(lt_le_trans ltr01 p1).
have base1 : 1 <= 2*(Q%:R : R).
  have q1 : 1 <= (Q%:R : R) by rewrite ler1n.
  have compare := ler_wpM2r (ltW Qr0) (ltac:(by rewrite ler1n) : (1:R)<=2).
  by move: compare; rewrite mul1r; exact: le_trans q1.
have root_A : real_power (2*(Q%:R : R)) p^-1 <= 2*Q%:R.
  by move: (@real_power_exponent_order_above_one R _ _ _ base1 inv_p1);
    rewrite (@real_power_one_exponent R _ (ltW Q2)).
have g_sign : (0 <= Lp nu_F g)%E.
  exact: (@measure_lp_norm_nonnegative R Y R^o (fun x : R => `|x|)
    (scalar_absolute_value_norm R) nu_F p (total_scalar_function g) measure_nu_F p1 g_meas).
have u_sign : (0 <= Lp nu u)%E.
  exact: (@measure_lp_norm_nonnegative R Y R^o (fun x : R => `|x|)
    (scalar_absolute_value_norm R) nu p (total_scalar_function u) measure_nu p1 u_meas).
have [C_g C_u] := @menne_3_15_height_constants R n Q p L Q0 p1 (ltac:(by rewrite ltW)).
have coeff_A : (((1*real_power (2*(Q%:R : R)) p^-1)%:E) <= (2*Q%:R : R)%:E)%E.
  by rewrite !lee_fin mul1r.
have coeff_A0 : (0 <= (2*Q%:R : R)%:E)%E by rewrite lee_fin ltW.
have coeff_J0 : (0 <= (2*real_power (2*C) p^-1)%:E)%E.
  by rewrite lee_fin mulr_ge0 ?ler0n ?real_power_nonnegative.
have added := leeD (leeD (le_trans estimate_A
  (lee_wpmul2r g_sign coeff_A))
  estimate_J) estimate_K.
apply: le_trans scope_upper (le_trans (leeD cover_norm (lexx _)) (le_trans added _)).
rewrite -(ge0_muleDl (Lp nu_F g) coeff_A0 coeff_J0) -EFinD.
apply: leeD.
- by apply: lee_wpmul2r; rewrite ?lee_fin.
- apply: le_trans (lee_wpmul2r u_sign (ltac:(by rewrite lee_fin) :
      (((12*L)*real_power C p^-1)%:E <= ((12:R)^+n.+1)%:E)%E)) _.
  by apply: lee_wpmul2l step_bound; rewrite lee_fin exprn_ge0 ?ler0n.
Qed.

End FiniteHeight.
