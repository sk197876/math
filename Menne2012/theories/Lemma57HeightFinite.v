(** Menne (2012), proof of Lemma 5.7(8), pp. 33–35.
    Combine the norms over the full fibres and the two
    collections of enlarged balls, using the strict-superlevel
    comparisons from the proof. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureAlmostUP
  MeasureFiniteClosure MeasurableFunctionUP RestrictedFunctionMeasurability CountablyMeasurableBasic
  CountablyMeasurableUP TotalScalarLpUP RealPower RealNormUP NormMetric MeasureLpNorm.
From Menne2010 Require Import HeightLayerNorm HeightLayerRestrictions.
From Menne2012 Require Import Lemma57HeightConstants.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHeightFinite.
Variables (R : realType) (X Y : choiceType) (m Q : nat).
Variables (psi : set X -> \bar R) (nu : set Y -> \bar R).
Variables (A J K : set X) (F : set Y).
Variables (d : X -> R) (g u : Y -> R) (p : R).
Local Notation nu_F := (measure_restrict nu F).
Local Notation Lp mu h := (total_scalar_lp_norm mu p%:E h).
Local Notation meas Z mu h := (@is_measure_measurable_function R Z
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
  mu (total_scalar_function h)).
Local Notation C := (((Q%:R : R)+1)*(12:R)^+m).

Theorem menne2012_5_7_8_finite_of_superlevels :
  is_measure psi -> is_measure nu -> (0 < Q)%N -> 1 <= p ->
  (psi setT < +oo)%E -> (nu_F setT < +oo)%E -> measure_countably_measurable nu setT ->
  measure_measurable psi A -> measure_measurable psi J -> measure_measurable psi K ->
  measure_almost_everywhere_on psi setT ((A `|` J) `|` K) ->
  meas X psi d -> meas Y nu_F g -> meas Y nu u ->
  (forall x, 0 <= d x) -> (forall y, 0 <= g y) -> (forall y, 0 <= u y) ->
  (forall s : R, 0 < s ->
    (psi (A `&` [set x | (s < d x)%R]) <=
      (2*Q%:R : R)%:E * nu (F `&` [set y | (s < g y)%R]))%E) ->
  (forall s : R, 0 < s ->
    (psi (J `&` [set x | (s < d x)%R]) <=
      (2*C)%:E * nu (F `&` [set y | (s < 3*g y)%R]))%E) ->
  (forall s : R, 0 < s ->
    (psi (K `&` [set x | (s < d x)%R]) <= C%:E * nu [set y | (s < 48*u y)%R])%E) ->
  (Lp psi d <= ((2*Q%:R + Q%:R*(12:R)^+m.+1)%:E) * Lp nu_F g +
    ((Q%:R*(12:R)^+m.+2)%:E) * Lp nu u)%E.
Proof.
move=> measure_psi measure_nu Q0 p1 finite_psi finite_nu_F count_nu
  meas_A meas_J meas_K cover d_meas g_meas u_meas d0 g0 u0 full high low.
have count_psi := finite_measurable_set_countably_measurable (measure_measurable_whole measure_psi) finite_psi.
have measure_F := measure_restrict_is_measure measure_nu F.
have count_F := finite_measurable_set_countably_measurable (measure_measurable_whole measure_F) finite_nu_F.
have count_part S : measure_countably_measurable (measure_restrict psi S) setT.
  apply: finite_measurable_set_countably_measurable.
  - exact: measure_measurable_whole (measure_restrict_is_measure measure_psi S).
  - rewrite /measure_restrict setIT; apply: le_lt_trans _ finite_psi.
    exact: (@measure_mono R X psi measure_psi S setT (fun _ _ => Logic.I)).
have part_meas S : meas X (measure_restrict psi S) d :=
  measurable_function_for_restricted_measure measure_psi S d_meas.
have q0 : 0 < (Q%:R : R) by rewrite ltr0n.
have C0 : 0 < C by rewrite mulr_gt0 ?addr_gt0 ?ltr01 ?exprn_gt0 ?ltr0n.
have two_q0 : 0 < 2*(Q%:R : R) by rewrite mulr_gt0 ?ltr0n.
have two_C0 : 0 < 2*C by rewrite mulr_gt0 ?ltr0n.
have meas_AJ := measure_measurable_union measure_psi meas_A meas_J.
have cover_whole := @menne_height_restricted_cover_norm R X psi measure_psi d p d_meas d0 p1
  setT (A `|` J) K count_psi (measure_measurable_whole measure_psi) meas_AJ meas_K cover.
have cover_AJ : measure_almost_everywhere_on psi (A `|` J) (A `|` J).
  by rewrite /measure_almost_everywhere_on setDv measure_empty.
have bound_AJ := @menne_height_restricted_cover_norm R X psi measure_psi d p d_meas d0 p1
  (A `|` J) A J count_psi meas_AJ meas_A meas_J cover_AJ.
have whole : measure_restrict psi setT = psi by apply: funext=> B; rewrite /measure_restrict setTI.
rewrite whole in cover_whole.
have full_level s : 0 < s ->
    (measure_restrict psi A [set x | (s < d x)%R] <=
      (2*Q%:R : R)%:E * nu_F [set y | (s < 1*g y)%R])%E.
  move=> s0; have -> : [set y | (s < 1*g y)%R] = [set y | (s < g y)%R].
    by apply/seteqP; split=> y /=; rewrite mul1r.
  exact: full s s0.
have bound_A := @menne_height_norm_of_superlevels R X Y (measure_restrict psi A) nu_F d g p (2*Q%:R) 1
  (measure_restrict_is_measure measure_psi A) measure_F (count_part A) count_F
  (part_meas A) g_meas d0 g0 p1 two_q0 ltr01 full_level.
have bound_J := @menne_height_norm_of_superlevels R X Y (measure_restrict psi J) nu_F d g p (2*C) 3
  (measure_restrict_is_measure measure_psi J) measure_F (count_part J) count_F
  (part_meas J) g_meas d0 g0 p1 two_C0 (ltr0n R 3) high.
have bound_K := @menne_height_norm_of_superlevels R X Y (measure_restrict psi K) nu d u p C 48
  (measure_restrict_is_measure measure_psi K) measure_nu (count_part K) count_nu
  (part_meas K) u_meas d0 u0 p1 C0 (ltr0n R 48) low.
have norm_g0 : (0 <= Lp nu_F g)%E.
  exact: (@measure_lp_norm_nonnegative R Y R^o (fun x : R => `|x|)
    (scalar_absolute_value_norm R) nu_F p (total_scalar_function g) measure_F p1 g_meas).
have norm_u0 : (0 <= Lp nu u)%E.
  exact: (@measure_lp_norm_nonnegative R Y R^o (fun x : R => `|x|)
    (scalar_absolute_value_norm R) nu p (total_scalar_function u) measure_nu p1 u_meas).
have [coeff_A coeff_J coeff_K] := @menne2012_5_7_8_height_constants R m Q p Q0 p1.
have first_cap : (Lp (measure_restrict psi A) d <= (2*Q%:R : R)%:E * Lp nu_F g)%E.
  have coefficient : (((1*real_power (2*(Q%:R : R)) p^-1)%:E) <= (2*Q%:R : R)%:E)%E.
    by rewrite lee_fin mul1r.
  exact: le_trans bound_A (lee_wpmul2r norm_g0 coefficient).
have high_cap : (Lp (measure_restrict psi J) d <= (Q%:R*(12:R)^+m.+1)%:E * Lp nu_F g)%E.
  have coefficient : (((3*real_power (2*C) p^-1)%:E) <= (Q%:R*(12:R)^+m.+1)%:E)%E.
    by rewrite lee_fin.
  exact: le_trans bound_J (lee_wpmul2r norm_g0 coefficient).
have low_cap : (Lp (measure_restrict psi K) d <= (Q%:R*(12:R)^+m.+2)%:E * Lp nu u)%E.
  have coefficient : (((48*real_power C p^-1)%:E) <= (Q%:R*(12:R)^+m.+2)%:E)%E.
    by rewrite lee_fin.
  exact: le_trans bound_K (lee_wpmul2r norm_u0 coefficient).
apply: le_trans (le_trans cover_whole (leeD bound_AJ (lexx _))) _.
apply: le_trans (leeD (leeD first_cap high_cap) low_cap) _.
by rewrite -ge0_muleDl ?lee_fin ?mulr_ge0 ?ler0n ?exprn_ge0 // -EFinD.
Qed.

End ComparisonHeightFinite.
