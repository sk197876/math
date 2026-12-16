(** OpenAI (2026), Lemma 5.2 and Proposition 5.4.
    The logarithmic rate of the source. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison ExcessSlope ContactRegularDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessRatio.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_excess_ratio_point]: blueprint eq:pk:regular-path.
    The exponential tangent bounds changes of either sign. *)
Lemma aer_excess_ratio_point (x y p : R) :
    0 < x -> 0 < y -> `|L x-L y| <= p -> `|1-x/y| <= E p-1.
Proof.
move=> xp yp near; rewrite -real_logarithm_ratio // ler_norml in near.
have [lo hi] := andP near.
have lp := real_exponential_tangent laws p.
have low := real_exponential_tangent laws (L (x/y)).
have high : E (L (x/y)) <= E p by rewrite real_exponential_order.
have pos : 0 < x/y := divr_gt0 xp yp.
rewrite (real_exponential_logarithm laws pos) in low high.
by rewrite ler_norml; apply/andP; split; lra.
Qed.

(** Source for [aer_excess_ratio_bound]: blueprint eq:pk:regular-path.
    Freeze the denominator at the beginning of a short
    interval, and use the bound for the ratio itself. *)
Lemma aer_excess_ratio_bound (x y p u C : R) :
    0 < x -> 0 < y -> 0 <= C ->
    `|L x-L y| <= p -> `|u| <= C*x ->
    u/x <= u/y + C*(E p-1).
Proof.
move=> xp yp cn near abs.
have le : `|u/x| <= C.
  by rewrite normrM normfV (gtr0_norm xp) ler_pdivrMr.
have eqn : u/x-u/y = (u/x)*(1-x/y) by field; rewrite ?(gt_eqF xp) ?(gt_eqF yp).
rewrite addrC -lerBlDr eqn.
apply: (le_trans (ler_norm _)).
rewrite normrM; apply: (le_trans (ler_wpM2r (normr_ge0 _) le)).
exact (ler_wpM2l cn (aer_excess_ratio_point xp yp near)).
Qed.

Local Lemma constant (c x : R) : diff (fun _ => c) x 0.
Proof.
move=> e ep; exists 1; split; first exact ltr01.
by move=> h _; rewrite subrr mul0r subrr normr0.
Qed.

(** Source for [aer_excess_ratio_derivative]: blueprint
    eq:pk:regular-path. Differentiate the smooth upper
    bound which agrees with the ratio at t. *)
Lemma aer_excess_ratio_derivative (f : R -> R) (t d C M y : R) :
    diff f t d -> diff (fun u => f u/y + C*(E (M*(u-t))-1)) t (d/y+C*M).
Proof.
move=> dd.
have df : diff (fun u => f u/y) t (d/y).
  have der := real_curve_derivative_scale y^-1 dd.
  have eqn : (fun u => y^-1*f u) = (fun u => f u/y) by apply: funext=> u; rewrite mulrC.
  by rewrite eqn mulrC in der.
apply: aer_contact_derivative_add df _.
apply: real_curve_derivative_scale.
have de : diff (fun u => E (M*(u-t))) t M.
  have der := real_curve_derivative_scale (E (-M*t)) (aer_inward_exponential_derivative M t).
  have eqn : (fun u => E (-M*t)*E (M*u)) = (fun u => E (M*(u-t))).
    apply: funext=> u; rewrite -(real_exponential_add laws).
    by have -> : -M*t+M*u = M*(u-t) by ring.
  by rewrite eqn mulrCA -(real_exponential_add laws) mulNr addNr
    (real_exponential_zero laws) mulr1 in der.
by have h := has_real_curve_derivative_subtract de (constant 1 t); rewrite subr0 in h.
Qed.

(** Source for [aer_excess_ratio_increment]: blueprint
    eq:ex:derivatives and eq:pk:regular-path. Neither the
    derivative nor an a priori modulus of the ratio is used. *)
Theorem aer_excess_ratio_increment (a b C M : R) (I f D : R -> R) :
    a <= b -> 0 <= C ->
    (forall t, a <= t <= b -> 0 < I t) ->
    (forall t, a <= t <= b -> {for t, continuous (I : line -> line)}) ->
    (forall t u, a <= t <= b -> a <= u <= b -> t <= u ->
      `|L (I u)-L (I t)| <= M*(u-t)) ->
    (forall t, a <= t <= b -> diff f t (D t)) ->
    (forall t, a <= t <= b -> `|f t| <= C*I t) ->
    (forall t, a <= t <= b -> D t <= C*I t) ->
    f b/I b-f a/I a <= (C+C*M)*(b-a).
Proof.
move=> ab cn pos ci log df bound rate.
apply: (@aer_excess_slope R a b (C+C*M) (fun u => (f u/I u : line)) ab).
- move=> t it; apply: cvgM; first exact (real_derivative_continuous_at (df _ it)).
  by apply: cvgV; [exact (lt0r_neq0 (pos _ it))|exact (ci _ it)].
move=> t it.
have [at0 tb] := andP it; have path := introT andP (conj at0 (ltW tb)).
exists (D t/I t+C*M); split.
- by rewrite lerD2r (ler_pdivrMr _ _ (pos _ path)) (rate _ path).
exists (fun u => f u/I t + C*(E (M*(u-t))-1)),1; split.
- exact (aer_excess_ratio_derivative C M (I t) (df _ path)).
- exact ltr01.
- by rewrite subrr mulr0 (real_exponential_zero laws) subrr mulr0 addr0.
move=> u /andP[tu ub] _.
have iu := introT andP (conj (le_trans at0 (ltW tu)) ub).
exact (aer_excess_ratio_bound (pos _ iu) (pos _ path) cn
  (log t u path iu (ltW tu)) (bound _ iu)).
Qed.
(** Source for [aer_excess_ratio_lipschitz]: blueprint
    eq:pk:regular-path. Apply the one-sided estimate to
    both signs of the derivative of the contact integral. *)
Theorem aer_excess_ratio_lipschitz (a b C M : R) (I f D : R -> R) :
    a <= b -> 0 <= C ->
    (forall t, a <= t <= b -> 0 < I t) ->
    (forall t, a <= t <= b -> {for t, continuous (I : line -> line)}) ->
    (forall t u, a <= t <= b -> a <= u <= b -> t <= u ->
      `|L (I u)-L (I t)| <= M*(u-t)) ->
    (forall t, a <= t <= b -> diff f t (D t)) ->
    (forall t, a <= t <= b -> `|f t| <= C*I t) ->
    (forall t, a <= t <= b -> `|D t| <= C*I t) ->
    `|f b/I b-f a/I a| <= (C+C*M)*(b-a).
Proof.
move=> ab cn pos ci log df bound rate.
have upper := @aer_excess_ratio_increment a b C M I f D ab cn pos ci log df bound
  (fun t it => le_trans (ler_norm _) (rate t it)).
have neg t (it : a <= t <= b) : diff (fun u => -f u) t (-D t).
  have h := real_curve_derivative_scale (-1) (df _ it).
  have eqn : (fun u => -1*f u) = (fun u => -f u) by apply: funext=> u; rewrite mulN1r.
  by rewrite eqn mulN1r in h.
have low := @aer_excess_ratio_increment a b C M I (fun t => -f t) (fun t => -D t)
  ab cn pos ci log neg (fun t it => ltac:(by rewrite normrN; exact (bound _ it)))
  (fun t it => ltac:(by apply: (le_trans (ler_norm _)); rewrite normrN; exact (rate _ it))).
by rewrite !mulNr in low; rewrite ler_norml; apply/andP; split; lra.
Qed.
End ExcessRatio.
