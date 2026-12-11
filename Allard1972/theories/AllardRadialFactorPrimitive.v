(** Allard (1972), proof of 5.1(1), p. 445.
    Apply Federer 2.9.20 to the weighted integrating factor
    on the compact positive interval. Replacing the derivative
    by its almost-everywhere formula preserves each prefix integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra.
From Federer Require Import RealMetricBackground StieltjesSubstitution LipschitzRealAbsoluteContinuity
  RealAbsoluteContinuityUP RealCurveDerivativeUP RealCurveDerivativeIntegrands
  LebesgueScalarMeasure MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureSubsetIntegral SubsetIntegralAlmostAgreement PartialFunctionUP SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialFactorPrimitive.
Variable R : realType.
Local Notation S := (real_line_metric R).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Variables (a b L : R) (h d : S -> R).
Local Notation I := [set x : S | (a <= x) && (x <= b)].

Theorem allard_radial_factor_prefix_integrals :
  a < b -> 0 <= L ->
  (forall x y : S, I x -> I y -> `|h x-h y| <= L * `|x-y|) ->
  measure_almost_everywhere_on lambda I [set x : S | has_real_curve_derivative h x (d x)] ->
  forall t : S, a <= t -> t <= b ->
    is_measure_subset_integral lambda `[a,t] (real_total_integrand d) (h t-h a)%:E.
Proof.
move=> ordered L0 local_lipschitz ae_derivative t a_t tb.
pose c := @segment_retraction R a b.
pose H := fun x : S => h (c x).
have clamp_range x : I (c x) := @segment_retraction_bounds R a b x (ltW ordered).
have clamp_identity x : I x -> c x = x := @segment_retraction_id R a b x.
have clamp_bound x y : `|c x-c y| <= `|x-y|.
  have max_bound (v x1 x2 : R) : `|Num.max v x1-Num.max v x2| <= `|x1-x2|.
    have right := ler_norm (x1-x2).
    have left : -(x1-x2) <= `|x1-x2| by rewrite -normrN ler_norm.
    rewrite ler_norml; case: (lerP v x1)=> h1; case: (lerP v x2)=> h2;
      rewrite ?(max_r h1) ?(max_l (ltW h1)) ?(max_r h2) ?(max_l (ltW h2));
      apply/andP; split; lra.
  have min_bound (v x1 x2 : R) : `|Num.min x1 v-Num.min x2 v| <= `|x1-x2|.
    have right := ler_norm (x1-x2).
    have left : -(x1-x2) <= `|x1-x2| by rewrite -normrN ler_norm.
    rewrite ler_norml; case: (lerP x1 v)=> h1; case: (lerP x2 v)=> h2;
      rewrite ?(min_l h1) ?(min_r (ltW h1)) ?(min_l h2) ?(min_r (ltW h2));
      apply/andP; split; lra.
  exact: le_trans (max_bound a _ _) (min_bound b x y).
have H_lip x y : `|H x-H y| <= L * `|x-y|.
  exact: le_trans (local_lipschitz (c x) (c y) (clamp_range x) (clamp_range y))
    (ler_wpM2l L0 (clamp_bound x y)).
have exact_integral := @lipschitz_real_derivative_integral_increment R H L a b L0 H_lip ordered t a_t tb.
rewrite /H (clamp_identity t (introT andP (conj a_t tb)))
  (clamp_identity a (introT andP (conj (lexx a) (ltW ordered)))) in exact_integral.
have null_endpoints : lambda ([set a] `|` [set b]) = 0%E.
  exact: (@measure_null_union R S lambda hL [set a] [set b]
    (lebesgue_scalar_singleton a) (lebesgue_scalar_singleton b)).
have null_exception := measure_null_union hL null_endpoints ae_derivative.
apply: (@subset_integral_almost_agreement R S lambda hL _ _ _ _ _ exact_integral).
apply: (@measure_null_subset R S lambda hL _ _ _ null_exception).
move=> x [inside no_agreement].
have /andP [ax xt] : (a <= x) && (x <= t) by exact: inside.
have xb := le_trans xt tb.
case: (eqVneq x a)=> [->|not_a]; first by left; left.
case: (eqVneq x b)=> [->|not_b]; first by left; right.
have x_I : I x by rewrite /= ax xb.
case: (pselect (has_real_curve_derivative h x (d x)))=> h_derivative.
  exfalso; apply: no_agreement.
  exists (d x)%:E; split; last by rewrite real_total_integrand_graph.
  apply/real_curve_derivative_integrand_graph; exists (d x); split=> //.
  have a_x : a < x by rewrite lt_neqAle eq_sym not_a ax.
  have x_b : x < b by rewrite lt_neqAle not_b xb.
  move=> e e0.
  have [v [v0 estimate]] := h_derivative e e0.
  pose w := Num.min (x-a) (b-x).
  have w0 : 0 < w by rewrite /w lt_min !subr_gt0 a_x x_b.
  exists (Num.min v w); split; first by rewrite lt_min v0 w0.
  move=> j /andP [j0 jsmall].
  have /andP [jv jw] : (`|j| < v) && (`|j| < w) by move: jsmall; rewrite lt_min.
  have /andP [ja jb] : (`|j| < x-a) && (`|j| < b-x) by move: jw; rewrite /w lt_min.
  have j_upper := ler_norm j.
  have j_lower : -`|j| <= j by rewrite lerNl -normrN ler_norm.
  have xj_I : I (x+j).
    change ((a <= x+j) && (x+j <= b)); apply/andP; split; lra.
  rewrite /H !(clamp_identity _ x_I) (clamp_identity _ xj_I).
  exact: estimate j (introT andP (conj j0 jv)).
by right; split.
Qed.

End RadialFactorPrimitive.
