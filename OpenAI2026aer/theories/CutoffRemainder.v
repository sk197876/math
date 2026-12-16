(** OpenAI (2026), Lemma 2.1(3), blueprint lt:monotonicity.
    We estimate the difference quotients uniformly before integration. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import RealMetricBackground CompactNearbyUniformContinuity NormDifferentialUP
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic StieltjesDistributionFunction.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import MeanCutoff InwardCalculus RealIntegrals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CutoffRemainder.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Variables f df : R -> R.
Hypothesis smooth : allard_slice_smooth f df.

(** Source for [aer_scalar_uniform_remainder]: blueprint lt:monotonicity,
    eq:lt:mon:derivative. Apply the two slope inequalities to a segment
    parametrised by the unit interval. *)
Lemma aer_scalar_uniform_remainder (M e : R) :
  0 < e -> exists d : R, 0 < d /\ forall x h : R,
    0 <= x <= M -> `|h| < d ->
    `|f (x+h)-f x-h*df x| <= e * `|h|.
Proof.
move=> e0.
have cont := @allard_radial_scalar_derivative_regular R f df smooth.1 smooth.2.
have near x (_ : ([set z : line | 0 <= z <= M]) x) (t : R) (t0 : 0 < t) :
    exists r : R, 0 < r /\ forall y : line, setT y ->
      mdist x y < r -> mdist (df x : line) (df y : line) < t.
  have far : nbhs (df x : line) (ball (df x : line) t) by apply/nbhs_ballP; exists t.
  have /nbhs_ballP[r r0 sub] := cont x _ far.
  by exists r; split=> // y _ hy; exact: (sub y hy).
have [d [d0 close]] := @metric_compact_uniform_nearby R line line setT
  [set z : line | 0 <= z <= M] df (@segment_compact R 0 M) (fun _ _ => I) near e e0.
exists d; split=> // x h hx small.
pose g t := f (h*t+x).
pose v t := h*df (h*t+x).
have dg t : D g t (v t).
  exact: (real_curve_derivative_compose (real_curve_derivative_from_differential
    ((allard_slice_smooth_affine h x).2 t))
    (real_curve_derivative_from_differential (smooth.2 (h*t+x)))).
have bound t (ht : 0 <= t <= 1) : `|v t-h*df x| <= e * `|h|.
  have step : mdist (x : line) (h*t+x : line) < d.
    change (is_true (`|x-(h*t+x)| < d)).
    rewrite distrC addrK normrM (ger0_norm (andP ht).1).
    by apply: le_lt_trans _ small; rewrite ler_piMr ?normr_ge0 //; exact: (andP ht).2.
  have delta : `|df (h*t+x)-df x| < e.
    by rewrite distrC; exact: (close x _ hx I step).
  by rewrite /v -mulrBr normrM mulrC; exact: (ler_wpM2r (normr_ge0 _) (ltW delta)).
have high : g 1-g 0 <= (h*df x+e * `|h|)*(1-0).
  apply: (@aer_upper_slope R g 0 1 _); first by rewrite ler01.
  move=> t ht.
  exists (v t); split; first exact: dg.
  by move: (bound _ ht); rewrite ler_norml=> /andP[_ hh]; lra.
have low : (h*df x-e * `|h|)*(1-0) <= g 1-g 0.
  apply: (@aer_lower_slope R g 0 1 _); first by rewrite ler01.
  move=> t ht.
  exists (v t); split; first exact: dg.
  by move: (bound _ ht); rewrite ler_norml=> /andP[ll _]; lra.
rewrite /g subr0 !mulr1 mulr0 add0r (addrC h x) in low high.
by rewrite ler_norml; apply/andP; split; lra.
Qed.
(** Source for [aer_cutoff_uniform_remainder]: blueprint lt:monotonicity,
    eq:lt:mon:derivative. The variable t denotes the squared distance. *)
Lemma aer_cutoff_uniform_remainder (c M e : R) :
  0 <= c -> 0 < M -> 0 < e -> exists d : R, 0 < d /\ forall t h : R,
    0 <= t <= M -> `|h| < d ->
    `|f ((c+h)*t)-f (c*t)-h*(t*df (c*t))| <= e * `|h|.
Proof.
move=> c0 M0 e0.
have [r [r0 close]] := aer_scalar_uniform_remainder (c*M) (divr_gt0 e0 M0).
exists (r/M); split; first by rewrite divr_gt0.
move=> t h /andP[t0 tM] small.
have hx : 0 <= c*t <= c*M by rewrite (mulr_ge0 c0 t0) (ler_wpM2l c0 tM).
have inc : `|h*t| < r.
  rewrite normrM (ger0_norm t0); apply: le_lt_trans (ler_wpM2l (normr_ge0 _) tM) _.
  by move: small; rewrite ltr_pdivlMr.
rewrite mulrDl (mulrA h t).
apply: (le_trans (close _ _ hx inc)).
rewrite normrM (ger0_norm t0) mulrCA mulrC ler_wpM2r ?normr_ge0 //.
by rewrite -{2}(divfK (lt0r_neq0 M0) e); apply: ler_wpM2l=> //; rewrite divr_ge0 ?ltW.
Qed.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation int a b := (is_measure_integral mu (real_total_integrand a) b%:E).

(** Source for [aer_cutoff_derivative]: blueprint lt:monotonicity,
    eq:lt:mon:derivative. Only the integral of the fixed weight
    enters the estimate for the remainder. *)
Theorem aer_cutoff_derivative (w t : X -> R) (F : R -> R) (M A c v : R) :
  0 < M -> 0 <= c -> (forall x, 0 <= w x) ->
  (forall x, w x != 0 -> 0 <= t x <= M) ->
  int w A -> (forall b, int (fun x => w x*f (b*t x)) (F b)) ->
  int (fun x => w x*(t x*df (c*t x))) v ->
  D F c v.
Proof.
move=> M0 c0 w0 bounded mass moments deriv e e0.
have pos : 0 < `|A|+1 by have := normr_ge0 A; lra.
pose q := e/(`|A|+1).
have q0 : 0 < q by rewrite /q divr_gt0.
have [r [r0 close]] := aer_cutoff_uniform_remainder c0 M0 q0.
exists r; split=> // h /andP[h0 small].
have diff := real_total_integral_subtract hm (moments (c+h)) (moments c).
have error := real_total_integral_subtract hm diff (real_total_integral_scale hm h deriv).
have bound : `|F (c+h)-F c-h*v| <= (q * `|h|)*A.
  apply: (aer_real_integral_bound hm error mass)=> x.
  case: (eqVneq (w x) 0)=> [->|nz]; first by rewrite !mul0r !mulr0 !subrr normr0.
  rewrite (mulrCA h) -!mulrBr normrM (ger0_norm (w0 x)) [leRHS]mulrC.
  exact: (ler_wpM2l (w0 x) (close _ _ (bounded x nz) small)).
have nz : h != 0 by move: h0; rewrite normr_gt0.
have eqn : (F (c+h)-F c)/h-v = (F (c+h)-F c-h*v)/h by field.
rewrite eqn normrM normfV ltr_pdivrMr //.
apply: (le_lt_trans bound).
rewrite mulrAC ltr_pM2r // /q mulrAC ltr_pdivrMr // ltr_pM2l //.
by have := ler_norm A; lra.
Qed.
End CutoffRemainder.
