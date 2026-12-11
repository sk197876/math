(** Federer (1969), 4.2.15, p. 411, last four lines: real-variable
    steps of the density estimate.  A nondecreasing function g with
    g(delta) - g(0) < c delta has, in every set of full L^1 measure,
    a point r in (0,delta) at which g has a derivative smaller than
    c; this is the use of 2.9.19, p. 163, in the printed proof.  The
    file also derives the derivative of g^m and compares one-sided
    lower limits of difference quotients with derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic LebesgueScalarMeasure
  EuclideanLebesgueBoxes RealBVDifferentiation StieltjesMonotone
  StieltjesImageMeasures RealCurveDerivativeUP RealCurveDerivativeIntegrands
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  SubsetIntegralAlmostConstantLower PositiveRadiusLimits ExtendedRealBounds
  PartialFunctionUP MonotoneStieltjesDifferentiation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MonotoneDerivative.
Variable R : realType.
Local Notation L1 := (@lebesgue_scalar_measure R).

(** Source for [lebesgue_scalar_not_point_ae]: L^1 almost every r
    differs from a given point, Federer 2.6.5, p. 120. *)
Lemma lebesgue_scalar_not_point_ae (p : R) :
  measure_almost_everywhere L1 [set x | x != p].
Proof.
apply: (measure_null_subset (@lebesgue_scalar_is_measure R) _
  (lebesgue_scalar_singleton p)).
by move=> x /= /negP; rewrite negbK => /eqP ->.
Qed.

(** Source for [monotone_derivative_below_slope]: if g is
    nondecreasing, G has full L^1 measure and
    g(delta) - g(0) < c delta, then some r in G with 0 < r < delta
    carries a derivative g'(r) < c.  Federer 4.2.15, p. 411: the
    inequality delta^-1 int_0^delta g' dL^1 <= delta^-1 g(delta)
    obtained from 2.9.19, p. 163. *)
Lemma monotone_derivative_below_slope (g : R -> R) (G : set R)
    (delta c : R) :
  (forall x y, x <= y -> g x <= g y) ->
  measure_almost_everywhere L1 G ->
  0 < delta -> g delta - g 0 < c * delta ->
  exists r v, 0 < r < delta /\ G r /\ has_real_curve_derivative g r v /\
    v < c.
Proof.
move=> hMono hG hDelta hGap.
have hc : 0 < c.
  have h0 : 0 <= g delta - g 0 by rewrite subr_ge0; apply: hMono; exact: ltW.
  by rewrite -(pmulr_lgt0 _ hDelta); exact: le_lt_trans h0 hGap.
case: (pselect (exists r v, 0 < r < delta /\ G r /\
  has_real_curve_derivative g r v /\ v < c)) => // hNone; exfalso.
have hVariation := monotone_locally_finite_variation hMono.
have [psip [psim hPair]] := induced_measure_pair_exists hVariation.
have [I [_ [hInt hBound]]] :=
  (federer_2_9_19 hVariation hPair).2 0 delta (ltW hDelta).
rewrite (monotone_curve_variation_eq hMono (ltW hDelta)) lee_fin in hBound.
have hAe : measure_almost_everywhere_on L1 `[0, delta]
    [set x | exists z, partial_function_graph
      (real_curve_absolute_derivative_integrand g) x z /\ (c%:E <= z)%E].
  apply/measure_almost_everywhere_on_implication.
  have hAll := measure_almost_everywhere_and (@lebesgue_scalar_is_measure R)
    (measure_almost_everywhere_and (@lebesgue_scalar_is_measure R) hG
      (monotone_real_derivative_exists_ae hMono))
    (measure_almost_everywhere_and (@lebesgue_scalar_is_measure R)
      (lebesgue_scalar_not_point_ae 0) (lebesgue_scalar_not_point_ae delta)).
  apply: (measure_almost_everywhere_mono (@lebesgue_scalar_is_measure R)
    _ hAll).
  move=> x [[hGx [v [hv0 hv]]] [hx0 hxd]] hx.
  exists `|v|%:E; split.
    by apply/real_curve_absolute_derivative_integrand_graph; exists v.
  rewrite lee_fin; apply: (le_trans _ (ler_norm v)).
  rewrite leNgt; apply/negP => hvc; apply: hNone; exists x, v.
  move: hx; rewrite /= in_itv /= => /andP [hx0' hxd'].
  split; last by [].
  by rewrite !lt_neqAle hx0' hxd' eq_sym hx0 hxd.
have hLower := subset_integral_almost_positive_constant_lower
  (@lebesgue_scalar_is_measure R) (lebesgue_scalar_segment_measurable 0 delta)
  hc hInt hAe.
rewrite lebesgue_scalar_segment ?(ltW hDelta) // subr0 -EFinM lee_fin in hLower.
have := le_trans hLower hBound; rewrite leNgt => /negP; apply.
exact: hGap.
Qed.

(** Source for [real_curve_power_derivative]: the derivative of
    g^m at r is m g(r)^(m-1) g'(r), the identity
    (f^(1/m))' = m^-1 f^((1-m)/m) f' of Federer 4.2.15, p. 411,
    written for f = g^m. *)
Lemma real_curve_power_derivative (g : R -> R) (m : nat) (r v : R) :
  has_real_curve_derivative g r v ->
  has_real_curve_derivative (fun x => g x ^+ m) r (v * (m%:R * g r ^+ m.-1)).
Proof.
move=> hg.
exact: (real_curve_derivative_compose hg
  (real_curve_power_actual_derivative _ m)).
Qed.

(** Source for [positive_radius_lower_limit_le_derivative]: a
    nonnegative function p below the difference quotients of f at r
    on positive increments has lower limit at most f'(r), Federer
    4.2.15, p. 412, line 3: M<T,u,r+> <= f'(r). *)
Lemma positive_radius_lower_limit_le_derivative (f : R -> R)
    (p : R -> \bar R) (r v : R) :
  has_real_curve_derivative f r v ->
  (forall h, 0 < h -> (p h <= ((f (r + h) - f r) / h)%:E)%E) ->
  (positive_radius_lower_limit p <= v%:E)%E.
Proof.
move=> hf hp; apply: extended_real_sup_least => b [e [he ->]].
apply/lee_addgt0Pr => eps heps.
have [d [hd hfd]] := hf eps heps.
pose h := Num.min e d / 2.
have hmin : 0 < Num.min e d by rewrite lt_min he hd.
have hh : 0 < h by rewrite /h divr_gt0.
have hhe : h < Num.min e d by rewrite /h; lra.
have hme : Num.min e d <= e by rewrite ge_min lexx.
have hmd : Num.min e d <= d by rewrite ge_min lexx orbT.
apply: (le_trans (extended_real_inf_lower _)).
  by exists h; split; [rewrite hh /=; exact: lt_le_trans hhe hme |].
apply: (le_trans (hp h hh)); rewrite lee_fin.
have := hfd h; rewrite gtr0_norm // hh /= => /(_ (lt_le_trans hhe hmd)).
rewrite ltr_norml => /andP [_ hlt]; lra.
Qed.
End MonotoneDerivative.
