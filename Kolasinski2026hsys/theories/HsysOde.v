(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    4.4 (lem:ode): the lower bound for non-decreasing solutions of the
    differential inequality 4.4(1). The proof follows the manuscript: F =
    f^(1/n) is extended to a non-decreasing function on R, Federer 2.9.19
    gives F' almost everywhere and 4.4(2), letting s decrease to tau in
    4.4(1) gives 4.4(3), and the two are combined. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring lra.
From Federer Require Import RealCurveDerivativeUP PuncturedRealLinearLimits
  RealCurveDerivativeLaws PartialFunctionUP PartialZeroExtension
  ExtendedRealOrderTopology MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence
  SummableRealFunctionUP RealMetricBackground CurveVariationUP CurveArcLength
  StieltjesMonotone StieltjesImageMeasures MonotoneStieltjesDifferentiation
  RealBVDerivativeIntegral RealCurveDerivativeIntegrands
  BoundaryRectifiabilityMonotone LebesgueScalarMeasure EuclideanLebesgueBoxes
  RealPower RealPowerContinuity RealPowerNaturalHausdorff.
From Kolasinski2026 Require Import HsysOdeTools.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Ode.
Variables (R : realType) (n : nat) (r c b : R) (F : R -> R).
Hypothesis hn : (0 < n)%N.
Hypothesis hc : 0 < c.
Hypothesis hb : 0 <= b.
Hypothesis hF : forall t, 0 < t -> t <= r -> 0 < F t.
Hypothesis hmono : forall t s, 0 < t -> t <= s -> s <= r -> F t <= F s.
Hypothesis hode : forall t s, 0 < t -> t < s -> s <= r ->
  F t ^+ n <= c * F s * (b * F s ^+ n + (F s ^+ n - F t ^+ n) / (s - t)).

Local Notation L := (@lebesgue_scalar_measure R).

(** Source for [hsys_ode_extension]: Kolasiński (2026), proof of 4.4: the
    extension of F to R by F(tau) = 0 for tau <= 0 and F(tau) = F(r) for
    tau > r. *)
Definition hsys_ode_extension (x : R) : R :=
  if x <= 0 then 0 else if x <= r then F x else F r.
Local Notation Fe := hsys_ode_extension.

(** Source for [hsys_ode_extensionE]: Kolasiński (2026), proof of 4.4: the
    extension agrees with F on (0, r]. *)
Lemma hsys_ode_extensionE x : 0 < x -> x <= r -> Fe x = F x.
Proof. by move=> hx hxr; rewrite /hsys_ode_extension leNgt hx /= hxr. Qed.

(** Source for [hsys_ode_extension0]: Kolasiński (2026), proof of 4.4,
    4.4(2): F(0) = 0. *)
Lemma hsys_ode_extension0 : Fe 0 = 0.
Proof. by rewrite /hsys_ode_extension lexx. Qed.

(** Source for [hsys_ode_extension_mono]: Kolasiński (2026), proof of 4.4:
    the extension is non-decreasing on R. *)
Lemma hsys_ode_extension_mono : 0 < r -> forall x y, x <= y -> Fe x <= Fe y.
Proof.
move=> hr x y hxy; rewrite /hsys_ode_extension.
have hFr : 0 < F r := hF hr (lexx r).
case: (leP x 0) => hx0.
  case: (leP y 0) => // hy0; case: (leP y r) => hyr //; last exact: ltW.
  exact/ltW/hF.
have hy0 : 0 < y := lt_le_trans hx0 hxy.
rewrite [y <= 0]leNgt hy0 /=.
case: (leP x r) => hxr; case: (leP y r) => hyr.
- exact: hmono.
- exact: hmono.
- by move: hxy hxr hyr; lra.
- by [].
Qed.

(** Source for [hsys_ode_derivative_ae]: Kolasiński (2026), proof of 4.4:
    by Federer 2.9.19, p. 163 ([monotone_stieltjes_derivative_ae]), F has a
    derivative F'(tau) in R at L^1 almost all tau. *)
Lemma hsys_ode_derivative_ae : 0 < r ->
  measure_almost_everywhere L
    [set x | exists v, 0 <= v /\ has_real_curve_derivative Fe x v].
Proof.
move=> hr; have hFe := hsys_ode_extension_mono hr.
have [psip [psim hp]] :=
  induced_measure_pair_exists (monotone_locally_finite_variation hFe).
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _
  (monotone_stieltjes_derivative_ae hFe hp)).
by move=> x [v [hv [hd _]]]; exists v.
Qed.

(** Source for [hsys_ode_integral]: Kolasiński (2026), 4.4(2): the integral
    of F' over [0, t] is at most F(t) - F(0) = F(t), by Federer 2.9.19, pp.
    164-165 ([real_bv_absolute_derivative_interval_integral]), where the
    variation of the non-decreasing F over [0, t] is F(t) - F(0), and |F'|
    = F'. *)
Lemma hsys_ode_integral t : 0 < t -> t <= r -> exists I : R,
  is_measure_subset_integral L `[0, t] (real_curve_derivative_integrand Fe)
    I%:E /\ I <= F t.
Proof.
move=> ht htr; have hr := lt_le_trans ht htr.
have hFe := hsys_ode_extension_mono hr.
have hv := monotone_locally_finite_variation hFe.
have [psip [psim hp]] := induced_measure_pair_exists hv.
have [I [_ [hI hIv]]] :=
  real_bv_absolute_derivative_interval_integral hv hp (ltW ht).
rewrite (monotone_curve_variation_eq hFe (ltW ht)) hsys_ode_extension0 subr0
  hsys_ode_extensionE // lee_fin in hIv.
exists I; split=> //.
rewrite /is_measure_subset_integral in hI *.
apply: measure_integral_graph_equivalent hI => x y.
have hg : partial_function_graph
    (real_curve_absolute_derivative_integrand Fe) x y <->
    partial_function_graph (real_curve_derivative_integrand Fe) x y.
  rewrite real_curve_absolute_derivative_integrand_graph
    real_curve_derivative_integrand_graph.
  split=> -[v [hd <-]]; exists v; split=> //;
    by rewrite ger0_norm //; exact: hsys_monotone_derivative_ge0 hd.
by rewrite !partial_function_zero_extension_graph hg.
Qed.

(** Source for [hsys_ode_derivative_lower]: Kolasiński (2026), 4.4(3): if
    0 < tau < t <= r, 2 b c F(t) <= 1 and F'(tau) in R, then f'(tau) = n
    F(tau)^(n-1) F'(tau) ([real_curve_power_derivative]); letting s
    decrease to tau in 4.4(1) gives f(tau) <= b c F(tau) f(tau) + c F(tau)
    f'(tau) <= f(tau)/2 + n c f(tau) F'(tau), hence F'(tau) >= (2 n
    c)^(-1). *)
Lemma hsys_ode_derivative_lower t tau v : 0 < tau -> tau < t -> t <= r ->
  2 * b * c * F t <= 1 -> has_real_curve_derivative Fe tau v ->
  (2 * n%:R * c)^-1 <= v.
Proof.
move=> htau htt htr hbt hd.
have htaur : tau <= r := le_trans (ltW htt) htr.
have hFtau : 0 < F tau := hF htau htaur.
have hFe1 := hsys_derivative_continuous hd.
have hdn := real_curve_power_derivative n hd.
have hFen := hsys_derivative_continuous hdn.
pose u h := c * Fe (tau + h) *
  (b * Fe (tau + h) ^+ n + (Fe (tau + h) ^+ n - Fe tau ^+ n) / h).
have hu : punctured_real_limit u
    (c * Fe tau * (b * Fe tau ^+ n + v * (n%:R * Fe tau ^+ n.-1))).
  apply: hsys_punctured_limit_mul; first exact: punctured_real_limit_scale.
  exact: punctured_real_limit_add (punctured_real_limit_scale b hFen) hdn.
have hle : F tau ^+ n <=
    c * Fe tau * (b * Fe tau ^+ n + v * (n%:R * Fe tau ^+ n.-1)).
  apply: (hsys_punctured_limit_lower hu); exists (r - tau); split.
    by rewrite subr_gt0 (lt_le_trans htt htr).
  move=> h hh hhr; have hs : tau < tau + h by rewrite ltrDl.
  have hsr : tau + h <= r by rewrite -lerBrDl ltW.
  have hs0 : 0 < tau + h := lt_trans htau hs.
  rewrite /u !hsys_ode_extensionE //.
  by have := hode htau hs hsr; rewrite addrAC subrr add0r.
rewrite hsys_ode_extensionE // in hle.
set y := F tau ^+ n in hle.
have hy : 0 < y := exprn_gt0 n hFtau.
have hFF : F tau * F tau ^+ n.-1 = y by rewrite -exprS prednK.
have hfd : F tau * (v * (n%:R * F tau ^+ n.-1)) = n%:R * y * v.
  by rewrite -hFF; ring.
have hle1 : y <= b * c * F tau * y + c * (n%:R * y * v).
  by rewrite -hfd; move: hle; congr (_ <= _); ring.
have hbc : b * c * F tau <= 2^-1.
  have hFt := hmono htau (ltW htt) htr.
  have hbc0 : 0 <= b * c by rewrite mulr_ge0 // ltW.
  have := ler_wpM2l hbc0 hFt; move: hbt; lra.
have h2 : y <= y / 2 + n%:R * c * y * v.
  have hbcy : b * c * F tau * y <= 2^-1 * y := ler_wpM2r (ltW hy) hbc.
  by move: hle1 hbcy; lra.
have h2nc : 0 < 2 * n%:R * c by rewrite !mulr_gt0 ?ltr0n.
rewrite -[_^-1]mul1r ler_pdivrMr // -(ler_pM2l hy) mulr1.
by move: h2; lra.
Qed.

(** Source for [hsys_ode_core]: Kolasiński (2026), proof of 4.4: if 2 b c
    F(t) <= 1, then combining 4.4(2) and 4.4(3) gives F(t) >= (2 n c)^(-1)
    t. *)
Theorem hsys_ode_core t : 0 < t -> t <= r -> 2 * b * c * F t <= 1 ->
  t <= 2 * n%:R * c * F t.
Proof.
move=> ht htr hbt; have hr := lt_le_trans ht htr.
have hm := lebesgue_scalar_is_measure R.
have [I [hI hIt]] := hsys_ode_integral ht htr.
have h2nc : 0 < 2 * n%:R * c by rewrite !mulr_gt0 ?ltr0n.
have hk : 0 < (2 * n%:R * c)^-1 by rewrite invr_gt0.
have hc0 := hsys_subset_integral_constant hm
  (lebesgue_scalar_segment_measurable 0 t)
  (lebesgue_scalar_segment (ltW ht)) hk.
rewrite subr0 in hc0.
pose D := [set x | exists v, 0 <= v /\ has_real_curve_derivative Fe x v].
have hD : L (~` D) = 0 := hsys_ode_derivative_ae hr.
have hae : measure_almost_everywhere_on L `[0, t]
    [set x | exists y,
      partial_function_graph (real_curve_derivative_integrand Fe) x y /\
      ((2 * n%:R * c)^-1%:E <= y)%E].
  apply: (measure_null_subset hm (B := [set 0] `|` [set t] `|` ~` D)).
    move=> x [hx hP]; rewrite /= in_itv /= in hx; case/andP: hx => hx0 hxt.
    have [->|hx0'] := eqVneq x 0; first by left; left.
    have [->|hxt'] := eqVneq x t; first by left; right.
    right => -[v [_ hd]]; apply: hP; exists v%:E; split; first by exists v.
    rewrite lee_fin; apply: (hsys_ode_derivative_lower _ _ htr hbt hd).
      by rewrite lt_neqAle eq_sym hx0'.
    by rewrite lt_neqAle hxt'.
  rewrite !(measure_null_union hm) // ?lebesgue_scalar_singleton //.
have := hsys_subset_integral_lower hm hc0 hI hae; rewrite lee_fin => hkt.
have hkF : (2 * n%:R * c)^-1 * t <= F t := le_trans hkt hIt.
by rewrite mulrC -ler_pdivrMr // mulrC.
Qed.

(** Source for [hsys_ode_min_root]: Kolasiński (2026), 4.4 for F =
    f^(1/n): F(t) >= min{(2 n c)^(-1) t, (2 b c)^(-1)} for 0 < t <= r,
    when b > 0. *)
Theorem hsys_ode_min_root t : 0 < t -> t <= r -> 0 < b ->
  Num.min ((2 * n%:R * c)^-1 * t) ((2 * b * c)^-1) <= F t.
Proof.
move=> ht htr hb0.
have h2nc : 0 < 2 * n%:R * c by rewrite mulr_gt0 ?mulr_gt0 ?ltr0n.
have h2bc : 0 < 2 * b * c by rewrite mulr_gt0 ?mulr_gt0.
case: (leP (2 * b * c * F t) 1) => h.
  rewrite ge_min; apply/orP; left.
  by rewrite mulrC ler_pdivrMr // mulrC; exact: hsys_ode_core.
rewrite ge_min; apply/orP; right.
by rewrite -[X in X <= _]mul1r ler_pdivrMr // mulrC ltW.
Qed.

(** Source for [hsys_ode_b0_root]: Kolasiński (2026), 4.4 for F = f^(1/n)
    in the case b = 0, where (2 b c)^(-1) = infinity: F(t) >= (2 n c)^(-1)
    t. *)
Theorem hsys_ode_b0_root t : b = 0 -> 0 < t -> t <= r ->
  (2 * n%:R * c)^-1 * t <= F t.
Proof.
move=> hb0 ht htr.
have h2nc : 0 < 2 * n%:R * c by rewrite mulr_gt0 ?mulr_gt0 ?ltr0n.
rewrite mulrC ler_pdivrMr // mulrC; apply: hsys_ode_core => //.
by rewrite hb0 mulr0 !mul0r ler01.
Qed.

End Ode.

Section OdeRealPower.
Variables (R : realType) (n : nat) (r c b : R) (f : R -> R).
Hypothesis hn : (0 < n)%N.
Hypothesis hc : 0 < c.
Hypothesis hb : 0 <= b.
Hypothesis hf : forall t, 0 < t -> t <= r -> 0 < f t.
Hypothesis hmono : forall t s, 0 < t -> t <= s -> s <= r -> f t <= f s.
Hypothesis hode : forall t s, 0 < t -> t < s -> s <= r ->
  f t <= c * real_power (f s) n%:R^-1 * (b * f s + (f s - f t) / (s - t)).

(** Source for [F]: Kolasiński (2026), proof of 4.4, F = f^(1/n). *)
Let F t := real_power (f t) n%:R^-1.


(** Source for [hn0]: Kolasiński (2026), 4.4, n > 0 as a real number.
    Supporting fact. *)
Let hn0 : (0 : R) < n%:R. Proof. by rewrite ltr0n. Qed.

(** Source for [hFn]: Kolasiński (2026), proof of 4.4, F^n = f on (0, r]. *)
Let hFn t : 0 < t -> t <= r -> F t ^+ n = f t.
Proof.
move=> ht htr; rewrite -real_power_natural_exponent ?real_power_nonnegative //.
by rewrite /F real_power_inverse_power // ltW // hf.
Qed.

(** Source for [hF]: Kolasiński (2026), proof of 4.4, F > 0 on (0, r]. *)
Let hF t : 0 < t -> t <= r -> 0 < F t.
Proof. by move=> ht htr; apply: real_power_strictly_positive; exact: hf. Qed.

(** Source for [hFmono]: Kolasiński (2026), proof of 4.4, F is
    non-decreasing on (0, r]. *)
Let hFmono t s : 0 < t -> t <= s -> s <= r -> F t <= F s.
Proof.
move=> ht hts hsr; have hs : 0 < s := lt_le_trans ht hts.
have htr : t <= r := le_trans hts hsr.
rewrite /F real_power_le_root ?real_power_nonnegative ?invr_gt0 //; last first.
  exact: ltW (hf ht htr).
rewrite invrK -/(F s) real_power_natural_exponent; last exact: ltW (hF hs hsr).
by rewrite hFn //; exact: hmono.
Qed.

(** Source for [hFode]: Kolasiński (2026), 4.4(1) written with
    F = f^(1/n). *)
Let hFode t s : 0 < t -> t < s -> s <= r ->
  F t ^+ n <= c * F s * (b * F s ^+ n + (F s ^+ n - F t ^+ n) / (s - t)).
Proof.
move=> ht hts hsr; have hs : 0 < s := lt_trans ht hts.
have htr : t <= r := le_trans (ltW hts) hsr.
by rewrite !hFn //; exact: hode.
Qed.

(** Source for [hsys_ode]: Kolasiński (2026), 4.4 (lem:ode): under 4.4(1),
    f(t) >= min{(2 n c)^(-1) t, (2 b c)^(-1)}^n for 0 < t <= r, when b >
    0; f^(1/n) is [real_power] (Federer 2.4.12). *)
Theorem hsys_ode t : 0 < t -> t <= r -> 0 < b ->
  Num.min ((2 * n%:R * c)^-1 * t) ((2 * b * c)^-1) ^+ n <= f t.
Proof.
move=> ht htr hb0; rewrite -hFn //.
have h := hsys_ode_min_root hn hc hb hF hFmono hFode ht htr hb0.
have hFt : 0 <= F t := ltW (hF ht htr).
have hmin : 0 <= Num.min ((2 * n%:R * c)^-1 * t) ((2 * b * c)^-1).
  rewrite le_min; apply/andP; split.
    by rewrite mulr_ge0 ?invr_ge0 ?mulr_ge0 ?ler0n // ltW.
  by rewrite invr_ge0 ?mulr_ge0 // ltW.
by apply: lerXn2r; rewrite ?nnegrE.
Qed.

(** Source for [hsys_ode_b0]: Kolasiński (2026), 4.4 (lem:ode) in the case
    b = 0: f(t) >= ((2 n c)^(-1) t)^n for 0 < t <= r. *)
Theorem hsys_ode_b0 t : b = 0 -> 0 < t -> t <= r ->
  ((2 * n%:R * c)^-1 * t) ^+ n <= f t.
Proof.
move=> hb0 ht htr; rewrite -hFn //.
have h := hsys_ode_b0_root hn hc hb hF hFmono hFode hb0 ht htr.
have hFt : 0 <= F t := ltW (hF ht htr).
have hl : 0 <= (2 * n%:R * c)^-1 * t.
  by rewrite mulr_ge0 ?invr_ge0 ?mulr_ge0 ?ler0n // ltW.
by apply: lerXn2r; rewrite ?nnegrE.
Qed.

End OdeRealPower.
