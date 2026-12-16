(** Kolasiński, Lemma 9.22, equations (ip:k) and (ip:v).
    Apply Menne 6.3 in its two scalar cases at the exponent
    specified in the manuscript, then normalise the norms. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  InnerMetric InnerNorm CoveringFamilyUP HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP RealPower.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation MollificationLpRestriction.
From Menne2012 Require Import InterpolationWeakStrongBall InterpolationWeakEndpointBall.
From MK2 Require Import DecayInterpolationExponents.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayInterpolationMenne.
Variable R : realType.
Local Notation IP m := (@euclidean_inner_productP R m).
Local Notation X m := (inner_metric_space (IP m)).
Local Notation NX m := (inner_norm (IP m)).
Local Notation Y m := (real_norm_metric_space (inner_norm_real_norm (IP m))).
Local Notation Leb m := (@euclidean_lebesgue_measure R m).
Local Notation B m := (@metric_open_ball R (X m)).
Local Notation omega m := (@euclidean_unit_ball_volume R m).
Local Notation L m S q := (total_scalar_lp (measure_restrict (Leb m) S) (q:R)%:E).
Local Notation N m S q := (finite_total_scalar_lp_norm (measure_restrict (Leb m) S) (q:R)%:E).
Local Notation W w x := ([ffun j => w j x]).
Local Notation p m := (@mk2_9_22_gradient_exponent R m).

Definition mk2_9_22_menne_convex_constant (m : nat) : R :=
  if m == 2%N then
    let K := 2*omega m in (64*real_power K (2:R)^-1+4*real_power (2*K) (2:R)^-1)/2
  else
    let q := ((m%:R-1)/(m%:R) : R) in
    let K := real_power (omega m) q*(1-q)^-1 in
    2*(2*K*(p m/(p m-1)))/m%:R.

Local Notation G m := ((2:R)^+(4 * m + 1)*(mk2_9_22_menne_convex_constant m* (omega m)^-1*(2:R)^+(3 * m + 2))).
Local Notation H m := ((2:R)^+(5 * m + 2)).

Definition mk2_9_22_interpolation_constant (m : nat) : R := Num.max (G m) (H m).

Lemma mk2_9_22_interpolation_constant_nonnegative m : 0 <= mk2_9_22_interpolation_constant m.
Proof.
have h : 0 <= H m by rewrite exprn_ge0 ?ler0n.
by rewrite /mk2_9_22_interpolation_constant le_max h orbT.
Qed.

Lemma mk2_9_22_menne_scalar_ball :
  forall m (a : X m) (s lambda M : R) (A : set (X m)) (u f : X m -> R) (w : 'I_m -> X m -> R)
    (interior_U : forall x, B m a s x -> norm_domain_interior (NX m) (B m a s : set (Y m)) x),
  let U := B m a s in
  let volume := lambda*s^+m in
  (2 <= m)%N -> 0 < s -> 0 < lambda -> lambda <= omega m/2 ->
  measure_measurable (Leb m) A -> A `<=` U -> ((Leb m) (U `\` A) <= volume%:E)%E ->
  L m U 1 u -> L m U 2 f -> 0 <= M -> (forall x, `|u x| <= M) ->
  (forall x, 0 <= f x) -> (forall x, U x -> NX m (W w x) <= f x) ->
  (forall j, @has_weak_derivative R m (U : set (Y m)) interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  L m U 2 u /\ N m U 2 u <= G m*real_power volume ((p m)^-1-(2:R)^-1)*N m U 2 f +
    H m*real_power volume ((2:R)^-1-1)*N m A 1 u.
Proof.
move=> m; case: (eqVneq m 2%N)=> [->|m_ne].
- move=> a s lambda M A u f w interior_U U volume _ s0 lambda0 lambda_cap measured_A inside omitted
    Lu Lf M0 bounded f0 grad weak.
  have volume0 : 0 < volume := mulr_gt0 lambda0 (exprn_gt0 _ s0).
  have volume_cap : volume <= omega 2*s^+2/2.
    have eq : omega 2*s^+2/2 = (omega 2/2)*s^+2 by ring.
    by rewrite eq; exact: (ler_wpM2r (sqr_ge0 s) lambda_cap).
  have exponent := @mk2_9_22_gradient_exponent_dimension_two R 2 erefl.
  have half := splitr (1:R); rewrite mul1r in half.
  have diff : (1:R)^-1-(2:R)^-1 = (2:R)^-1 by rewrite invr1; lra.
  have lower : (2:R)^-1-1 = - (2:R)^-1 by lra.
  rewrite exponent diff lower /mk2_9_22_menne_convex_constant eqxx.
  exact: (@menne_6_3_ltwo_endpoint_scalar_ball R a s volume A u f w interior_U M
    volume0 s0 volume_cap measured_A inside omitted Lu Lf M0 bounded f0 grad weak).
move=> a s lambda M A u f w interior_U U volume dim2 s0 lambda0 lambda_cap measured_A inside omitted
  Lu Lf _ _ f0 grad weak.
have dim : (2 < m)%N by rewrite ltn_neqAle eq_sym m_ne dim2.
have dim0 : (0 < m)%N := ltn_trans (ltnSn 0) (ltn_trans (ltnSn 1) dim).
have /andP[p1 p2] := @mk2_9_22_gradient_exponent_subcritical R m dim.
have inv_p := @mk2_9_22_gradient_exponent_inverse R m dim0.
have volume0 : 0 < volume := mulr_gt0 lambda0 (exprn_gt0 _ s0).
have volume_cap : volume <= omega m*s^+m/2.
  have eq : omega m*s^+m/2 = (omega m/2)*s^+m by ring.
  by rewrite eq; exact: (ler_wpM2r (exprn_ge0 _ (ltW s0)) lambda_cap).
have diff : (p m)^-1-(2:R)^-1 = (m%:R:R)^-1 by rewrite inv_p mul1r addrAC subrr add0r.
have lower : (2:R)^-1-1 = - (2:R)^-1.
  have half := splitr (1:R); rewrite mul1r in half; lra.
rewrite diff lower /mk2_9_22_menne_convex_constant (negbTE m_ne).
exact: (@menne_6_3_ltwo_weak_scalar_ball R m a s volume (p m) A u f w interior_U
  dim p1 p2 inv_p volume0 s0 volume_cap measured_A inside omitted Lu Lf f0 grad weak).
Qed.

Theorem mk2_9_22_menne_scalar_interpolation m (a : X m) (s lambda M : R) (A : set (X m))
    (u f : X m -> R) (w : 'I_m -> X m -> R)
    (interior_U : forall x, B m a s x -> norm_domain_interior (NX m) (B m a s : set (Y m)) x) :
  let U := B m a s in
  let mR := (m%:R:R) in
  (2 <= m)%N -> 0 < s -> 0 < lambda -> lambda <= omega m/2 ->
  measure_measurable (Leb m) A -> A `<=` U -> ((Leb m) (U `\` A) <= (lambda*s^+m)%:E)%E ->
  L m U 1 u -> L m U 2 f -> 0 <= M -> (forall x, `|u x| <= M) ->
  (forall x, 0 <= f x) -> (forall x, U x -> NX m (W w x) <= f x) ->
  (forall j, @has_weak_derivative R m (U : set (Y m)) interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  L m U 2 u /\ real_power s (-((mR+2)/2))*N m U 2 u <=
    mk2_9_22_interpolation_constant m*(real_power lambda mR^-1*(real_power s (-(mR/2))*N m U 2 f) +
      real_power lambda (-(1/2))*(real_power s (-mR-1)*N m A 1 u)).
Proof.
move=> U mR dim2 s0 lambda0 lambda_cap measured_A inside omitted Lu Lf M0 bounded f0 grad weak.
have [membership raw] := @mk2_9_22_menne_scalar_ball m a s lambda M A u f w interior_U
  dim2 s0 lambda0 lambda_cap measured_A inside omitted Lu Lf M0 bounded f0 grad weak.
split=> //.
have Lmu := @euclidean_lebesgue_is_measure R m.
have Lu_A := @gt_7_2_restriction_lp_bound R (X m) (measure_restrict (Leb m) U)
  (measure_restrict_is_measure Lmu U) 1 (lexx _) A (measure_restrict_measurable _ measured_A) u Lu.
have restricted : measure_restrict (measure_restrict (Leb m) U) A = measure_restrict (Leb m) A.
  apply: funext=> S; rewrite /measure_restrict setIA.
  have -> : U `&` A=A by apply/seteqP; split=> x; [by move=> []|move=> Ax; split=> //; exact: inside].
  by [].
rewrite restricted in Lu_A.
have g0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (measure_restrict_is_measure Lmu U) (2:R)%:E) Lf.
have lo0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (measure_restrict_is_measure Lmu A) (1:R)%:E) Lu_A.1.
apply: (@mk2_9_22_normalise_menne_interpolation R m s lambda (G m) (H m) (mk2_9_22_interpolation_constant m)
  (N m U 2 u) (N m U 2 f) (N m A 1 u) dim2 s0 lambda0 _ _ g0 lo0 raw).
- by rewrite /mk2_9_22_interpolation_constant le_max lexx.
by rewrite /mk2_9_22_interpolation_constant le_max lexx orbT.
Qed.

End DecayInterpolationMenne.
