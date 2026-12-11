(** Giusti (2003), Theorems 2.12 and 2.13, pp. 64–65.
    The strict upper piece lies in the lower-exponent space, and the
    closed lower piece lies in the higher-exponent space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureDensityNullSets MeasureIntegralGraphEquivalence MeasureIntegralComparison
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP
  RealMetricBackground RealPower RealPowerSuccessor RealPowerContinuity
  SummableRealFunctionUP SummableRealArithmetic ExtendedRealOrderTopology.
From Giusti2003 Require Import MarcinkiewiczPieceFubini MarcinkiewiczPieceMoments.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteCuts.
Variable R : realType.

Lemma giusti_marcinkiewicz_power_upper (p s c a : R) :
  s < p -> 0 < c -> c < a ->
  real_power a s <= real_power c (s-p) * real_power a p.
Proof.
move=> hsp hc ha.
have haP := lt_trans hc ha.
have hDiff : 0 < p-s by rewrite subr_gt0.
have h := @real_power_monotone R c a (p-s) (ltW hc) (ltW ha) hDiff.
have hcP := real_power_strictly_positive (p-s) hc.
have haP' := real_power_strictly_positive (p-s) haP.
have hInv : (real_power a (p-s))^-1 <= (real_power c (p-s))^-1.
  by rewrite lef_pV2 //.
have e : real_power a s = real_power a p * real_power a (s-p).
  by rewrite -real_power_add_exponents_positive // addrCA subrr addr0.
rewrite e [real_power c _ * _]mulrC.
rewrite -opprB !real_power_negative_exponent //.
exact: (@ler_wpM2l R (real_power a p) (real_power_nonnegative _ _) _ _ hInv).
Qed.

Lemma giusti_marcinkiewicz_power_lower (p r c a : R) :
  0 < p -> p < r -> 0 <= a -> a <= c ->
  real_power a r <= real_power c (r-p) * real_power a p.
Proof.
move=> hp hpr ha hac.
have hr := lt_trans hp hpr.
have hDiff : 0 < r-p by rewrite subr_gt0.
have [->|ha0] := eqVneq a 0.
- by rewrite !real_power_zero_base ?gt_eqF // mulr0.
have haP : 0 < a by rewrite lt_neqAle eq_sym ha0 ha.
have e : real_power a r = real_power a p * real_power a (r-p).
  by rewrite -real_power_add_exponents_positive // addrCA subrr addr0.
rewrite e [real_power c _ * _]mulrC.
exact: (@ler_wpM2l R (real_power a p) (real_power_nonnegative _ _) _ _
  (@real_power_monotone R a c (r-p) ha hac hDiff)).
Qed.

Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable u : X -> real_line_metric R.
Hypotheses (hU : is_measure_measurable_function mu (partial_function_total u))
  (hu : forall x, 0 <= u x).

Lemma giusti_marcinkiewicz_finite_cut (cut : R -> R -> bool) (t q p C b : R) :
  0 <= C ->
  measure_measurable mu [set x | cut t (u x)] ->
  (forall x, cut t (u x) -> real_power (u x) q <= C * real_power (u x) p) ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (u x) p)) b%:E ->
  exists c : R,
    giusti_marcinkiewicz_piece_moment mu u cut q t = c%:E /\ c <= C*b.
Proof.
move=> hC hCut hPower hi.
have hI := @giusti_marcinkiewicz_piece_moment_integral R X mu hMu u hU hu cut q t hCut.
have hJ := @real_total_integral_scale R X mu hMu _ _ C hi.
have hLe : (giusti_marcinkiewicz_piece_moment mu u cut q t <= (C*b)%:E)%E.
  apply: (measure_integral_monotone hMu hI hJ).
  apply: (measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=> x _.
  exists (giusti_marcinkiewicz_piece_value u cut q t x)%:E, (C * real_power (u x) p)%:E.
  split; first by [].
  split; first by apply/real_total_integrand_graph.
  rewrite lee_fin /giusti_marcinkiewicz_piece_value.
  by case: ifP=> hx; [exact: hPower | exact: mulr_ge0 hC (real_power_nonnegative _ _)].
have hPos : (0 <= giusti_marcinkiewicz_piece_moment mu u cut q t)%E.
  apply: (measure_integral_monotone hMu (measure_extended_zero_integral hMu) hI).
  apply: (measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=> x _.
  exists 0%E, (giusti_marcinkiewicz_piece_value u cut q t x)%:E.
  split; first by [].
  split; first by [].
  rewrite lee_fin /giusti_marcinkiewicz_piece_value.
  by case: ifP=> // _; exact: real_power_nonnegative.
case e : (giusti_marcinkiewicz_piece_moment mu u cut q t) hLe hPos=> [c| |] hLe hPos.
- exists c; split=> //; exact hLe.
- by move: hLe; rewrite leye_eq.
by move: hPos.
Qed.

Theorem giusti_2_12_finite_upper_piece (t gamma p s b : R) :
  0 < t -> 0 < gamma -> s < p ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (u x) p)) b%:E ->
  exists c : R,
    giusti_marcinkiewicz_piece_moment mu u (giusti_marcinkiewicz_strict_cut gamma) s t = c%:E /\
    c <= real_power (gamma*t) (s-p)*b.
Proof.
move=> ht hg hsp hi.
apply: (giusti_marcinkiewicz_finite_cut (real_power_nonnegative _ _)
  (@giusti_marcinkiewicz_strict_section R X mu hMu u hU gamma t) _ hi).
by move=> x hx; exact: (giusti_marcinkiewicz_power_upper hsp (mulr_gt0 hg ht) hx).
Qed.

Theorem giusti_2_13_finite_lower_piece (t gamma p r b : R) :
  0 < p -> p < r ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (u x) p)) b%:E ->
  exists c : R,
    giusti_marcinkiewicz_piece_moment mu u (giusti_marcinkiewicz_closed_cut gamma) r t = c%:E /\
    c <= real_power (gamma*t) (r-p)*b.
Proof.
move=> hp hpr hi.
apply: (giusti_marcinkiewicz_finite_cut (real_power_nonnegative _ _)
  (@giusti_marcinkiewicz_closed_section R X mu hMu u hU gamma t) _ hi).
by move=> x hx; exact: (giusti_marcinkiewicz_power_lower hp hpr (hu x) hx).
Qed.
End FiniteCuts.
