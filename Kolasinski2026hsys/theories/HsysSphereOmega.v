(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.6 (lem:sphere), first sentences: for ϱ ∈ D(J, R),
    J = {s : 0 < s < 1}, the function ω : R → R,

      ω(t) = ∫_{sup{t,0}}^1 ϱ dL^1    for t ∈ R,

    is of class ∞, ω'(t) = -ϱ(t), ω(t) = 0 for t >= sup spt ϱ, and ω is
    constant on {t : t <= inf spt ϱ}.

    The test function ϱ is a real function of class ∞ (Federer 3.1.11,
    p. 220) vanishing outside [a, b], 0 < a <= b < 1. The integral is the
    subset integral of Federer 2.4.10, p. 85, over the segment
    [sup{t,0}, 1], stated for t <= 1; for t > 1 the oriented integral of
    the text vanishes, and so does ω(t), since t >= b. ω is obtained as
    P(1) - P(sup{t,0}) for the primitive P(t) = ∫_0^t ϱ dL^1 of Federer
    3.2.33, p. 270 ([bounded_scalar_prefix_primitive_exists],
    [continuous_scalar_prefix_derivative]), applied to the normalised
    density (ϱ + C)/(2C) with values in [0, 1]; class ∞ follows from
    Federer 3.2.33 ([scalar_primitive_of_smooth_density_smooth]). The
    derivative ω' = -ϱ holds on all of R, since ω is locally constant
    off [a, b]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype lra ring.
From Federer Require Import Hom RealNormUP RealMetricBackground
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension MeasureUP MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureStepIntegralIdentification
  CharacteristicFunctionUP MeasureCharacteristicIntegral
  SummableRealFunctionUP SummableRealArithmetic DensityCharacteristicIntegral
  RealSubsetIntegralGraph LebesgueScalarMeasure EuclideanLebesgueBoxes
  BoundedScalarPrefixPrimitive ContinuousScalarPrefixDifferentiation
  RealSegmentIntegralDifference FiniteSubsetRealConstantBounds
  ScalarClassZeroMeasurable ContinuousSegmentBound RealOpenIntervals
  NormDifferentialUP NormClassOneUP NormHigherCurveDerivativeUP
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives LocalRealDerivativeAgreement
  RealDerivativeContinuity ScalarSmoothPrimitive ContinuousMultilinearUP
  ContinuousMultilinearSealed NormRegularity NormRegularityOperations
  NormOpenDomainLaws.
From Kolasinski2026 Require Import HsysCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Omega.
Variable R : realType.
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation ext f := (partial_function_total
  (fun t : real_line_metric R => ((f t)%:E : extended_real_line R))).

(** Source for [hsys_subset_integral_ext]: Federer 2.4.10, p. 85: the
    subset integral of a real function does not depend on whether it is
    written as a total extended-real function or through the embedding
    of real functions ([real_total_embedding_graph]). Supporting lemma. *)
Lemma hsys_subset_integral_ext (A : set R) (f : R -> R) (z : \bar R) :
  is_measure_subset_integral L1 A (ext f) z <->
  is_measure_subset_integral L1 A (real_total_integrand f) z.
Proof.
rewrite /is_measure_subset_integral.
have e x y : partial_function_graph (partial_function_zero_extension
      (0 : extended_real_line R) A (ext f)) x y <->
    partial_function_graph (partial_function_zero_extension
      (0 : extended_real_line R) A (real_total_integrand f)) x y.
  rewrite !partial_function_zero_extension_graph.
  by rewrite (real_total_embedding_graph (f : R -> real_line_metric R)).
split; apply: measure_integral_graph_equivalent => x y; first exact: e.
exact: iff_sym (e x y).
Qed.

Variables (rho : R -> R) (a b : R).
Hypothesis hrho : norm_class_all_orders GS GS (fun _ => True)
  (rho : R^o -> R^o).
Hypotheses (ha : 0 < a) (hab : a <= b) (hb : b < 1).
Hypothesis hrho0 : forall s, ~ (a <= s <= b) -> rho s = 0.

Let hL1 := lebesgue_scalar_is_measure R.

(** Source for [hsys_rho_class_zero]: Federer 3.1.11, p. 220: a function
    of class ∞ is of class 0, that is, continuous. *)
Lemma hsys_rho_class_zero : norm_class_zero NS NS (fun _ => True) rho.
Proof. exact: (norm_class_zeroP _ _ _ _).1 (hrho 0). Qed.

(** Source for [hsys_rho_limit_zero]: Federer 3.1.1, p. 210: if ϱ
    vanishes at points arbitrarily close to s, then ϱ(s) = 0, by the
    continuity of ϱ. Supporting lemma. *)
Lemma hsys_rho_limit_zero (s : R) :
  (forall d, 0 < d -> exists h, `|h| < d /\ rho (s + h) = 0) -> rho s = 0.
Proof.
move=> hs; apply/eqP; apply: contraT => hne.
have he : 0 < `|rho s| by rewrite normr_gt0.
have [_ hc] := @hsys_rho_class_zero s Logic.I.
have [d [hd hcd]] := hc _ he.
have [h [hh h0]] := hs d hd.
have := hcd h Logic.I hh; rewrite h0 sub0r normrN; by rewrite ltxx.
Qed.

(** Source for [hsys_rho_vanish]: Kolasiński (2026), 3.6: spt ϱ ⊆ [a, b];
    by continuity ϱ also vanishes at a and at b, so ϱ(s) = 0 for s <= a
    and for s >= b. *)
Lemma hsys_rho_vanish (s : R) : s <= a \/ b <= s -> rho s = 0.
Proof.
move=> hs.
have [hsa|hsa] := ltP s a.
  by apply: hrho0 => /andP[h _]; move: h; rewrite leNgt hsa.
have [hsb|hsb] := ltP b s.
  by apply: hrho0 => /andP[_ h]; move: h; rewrite leNgt hsb.
case: hs => hs.
- have esa : s = a by apply/eqP; rewrite eq_le hs hsa.
  apply: hsys_rho_limit_zero => d hd; exists (- (d / 2)); split.
    by rewrite normrN gtr0_norm ?divr_gt0 //; lra.
  by apply: hrho0 => /andP[h _]; rewrite esa in h; lra.
- have esb : s = b by apply/eqP; rewrite eq_le hs hsb.
  apply: hsys_rho_limit_zero => d hd; exists (d / 2); split.
    by rewrite gtr0_norm ?divr_gt0 //; lra.
  by apply: hrho0 => /andP[_ h]; rewrite esb in h; lra.
Qed.

(** Source for [hsys_rho_bound]: the continuous function ϱ (Federer
    3.1.11, p. 220) is bounded on the compact segment [a, b]
    ([continuous_positive_segment_bound]), and ϱ = 0 outside [a, b]. *)
Lemma hsys_rho_bound : exists C : R, 0 < C /\ forall s, `|rho s| <= C.
Proof.
have hc := scalar_class_zero_continuous hsys_rho_class_zero.
have [M [hM hMb]] := continuous_positive_segment_bound a b hc.
exists M; split=> // s.
have [hs|hs] := boolP (a <= s <= b); first exact: hMb.
rewrite hrho0 ?normr0; first exact: ltW.
by move=> h; move: hs; rewrite h.
Qed.

(** Source for [hsys_rho_primitive]: Federer 3.2.33, p. 270: the
    primitive P(t) = ∫_0^t ϱ dL^1, 0 <= t <= 1, exists and P'(t) = ϱ(t)
    for 0 < t < 1. With |ϱ| <= C, the density ψ = (ϱ + C)/(2C) takes
    values in [0, 1], and P(t) = 2C ∫_0^t ψ dL^1 - C t by Federer
    2.4.4(3)(4), p. 82, and 2.4.10, p. 85. *)
Lemma hsys_rho_primitive : exists P : R -> R,
  (forall t, 0 <= t <= 1 ->
    is_measure_subset_integral L1 `[0, t] (ext rho) (P t)%:E) /\
  (forall t, 0 < t < 1 -> has_real_curve_derivative P t (rho t)).
Proof.
have [C [hC hCb]] := hsys_rho_bound.
have hC2 : 0 < 2 * C by rewrite mulr_gt0.
pose psi s := (2 * C)^-1 * (rho s + C).
have hpsi s : 0 <= psi s <= 1.
  have := hCb s; rewrite ler_norml => /andP[h1 h2].
  rewrite /psi; apply/andP; split.
    by apply: mulr_ge0; [rewrite invr_ge0; exact: ltW | lra].
  by rewrite ler_pdivrMl // mulr1; lra.
have hpsi0 : norm_class_zero NS NS (fun _ => True) psi.
  apply: (norm_class_zeroP GS GS _ _).1.
  have h1 := norm_class_add (hrho 0)
    (@norm_class_constant R R^o R^o NS NS GS GS (fun _ => True) C 0
      (fun x _ => norm_full_domain_interior NS x)).
  have h2 := norm_class_scale (2 * C)^-1 h1.
  exact: h2.
have [P1 hP1] := bounded_scalar_prefix_primitive_exists
  (scalar_class_zero_extended_measurable hpsi0) hpsi.
exists (fun t => 2 * C * P1 t - C * t); split.
- move=> t /andP[ht0 ht1].
  have hseg : measure_measurable L1 `[0, t] :=
    lebesgue_scalar_segment_measurable 0 t.
  pose ind s : R := if s \in `[0, t] then 1 else 0.
  have hind : is_characteristic_function `[0, t] ind.
    split=> s hs; rewrite /ind; first by rewrite ifT //; exact: mem_set.
    by rewrite ifF //; apply/negP => /set_mem.
  have hi1 := measure_characteristic_integral hL1 hind hseg.
  rewrite (lebesgue_scalar_segment ht0) subr0 in hi1.
  pose g1 s := if s \in `[0, t] then psi s else 0.
  have hon1 s : `[0, t] s -> g1 s = psi s.
    by move=> hs; rewrite /g1 ifT //; exact: mem_set.
  have hoff1 s : ~ `[0, t] s -> g1 s = 0.
    by move=> hs; rewrite /g1 ifF //; apply/negP => /set_mem.
  have hg1 : is_measure_integral L1 (real_total_integrand g1) (P1 t)%:E.
    apply/(real_subset_integral_total L1 _ hon1 hoff1).
    by apply/hsys_subset_integral_ext; apply: hP1; rewrite ht0.
  have hc := real_total_integral_subtract hL1
    (real_total_integral_scale hL1 (2 * C) hg1)
    (real_total_integral_scale hL1 C hi1).
  have hon2 s : `[0, t] s -> 2 * C * g1 s - C * ind s = rho s.
    move=> hs; rewrite (hon1 s hs) /ind ifT ?mem_set // /psi mulr1.
    by rewrite mulrA mulfV ?gt_eqF // mul1r addrK.
  have hoff2 s : ~ `[0, t] s -> 2 * C * g1 s - C * ind s = 0.
    move=> hs; rewrite (hoff1 s hs) /ind ifF ?mulr0 ?subr0 //.
    by apply/negP => /set_mem.
  apply/hsys_subset_integral_ext.
  apply/(real_subset_integral_total L1 _ hon2 hoff2).
  exact: hc.
- move=> t ht.
  have hP1d := continuous_scalar_prefix_derivative hpsi0 hP1
    (conj (andP ht).1 (andP ht).2 : real_open_interval 0 1 t).
  have hl : has_real_curve_derivative (fun y => C * y) t C.
    have := hsys_affine_derivative C 0 t.
    have -> : (fun y => C * y + 0) = (fun y => C * y).
      by apply: funext => y; rewrite addr0.
    by [].
  have hd := has_real_curve_derivative_subtract
    (real_curve_derivative_scale (2 * C) hP1d) hl.
  suff <- : 2 * C * psi t - C = rho t by exact: hd.
  by rewrite /psi mulrA mulfV ?gt_eqF // mul1r addrK.
Qed.

(** Source for [hsys_primitive_flat]: Federer 2.4.10, p. 85, and 2.5.17,
    p. 111: if ϱ = 0 on [u, v] ⊆ [0, 1], then P(v) = P(u)
    ([lebesgue_segment_integral_finite_difference],
    [finite_subset_real_constant_bounds]). Supporting lemma. *)
Lemma hsys_primitive_flat (P : R -> R) (u v : R) :
  (forall t, 0 <= t <= 1 ->
    is_measure_subset_integral L1 `[0, t] (ext rho) (P t)%:E) ->
  0 <= u -> u <= v -> v <= 1 -> (forall s, u <= s <= v -> rho s = 0) ->
  P v = P u.
Proof.
move=> hP hu huv hv h0.
have hu1 : 0 <= u <= 1 by rewrite hu (le_trans huv hv).
have hv1 : 0 <= v <= 1 by rewrite (le_trans hu huv) hv.
have hd :=
  lebesgue_segment_integral_finite_difference hu huv (hP u hu1) (hP v hv1).
have hb0 s : `[u, v] s -> 0 <= rho s <= 0.
  by rewrite /= in_itv /= => hs; rewrite h0 // lexx.
have := finite_subset_real_constant_bounds hL1
  (lebesgue_scalar_segment_measurable u v) (lebesgue_scalar_segment huv)
  hb0 hd.
rewrite !mul0r => /andP[h1 h2].
by apply/eqP; rewrite -subr_eq0 eq_le h2 h1.
Qed.

(** Source for [hsys_sphere_omega]: Kolasiński (2026), proof of 3.6,
    first sentences: ω(t) = ∫_{sup{t,0}}^1 ϱ dL^1 (stated for t <= 1,
    Federer 2.4.10, p. 85) is of class ∞ (Federer 3.1.11, p. 220, and
    3.2.33, p. 270), ω'(t) = -ϱ(t) (for every t ∈ R; the text states it
    for t ∈ J), ω(t) = 0 for t >= b ≥ sup spt ϱ, and ω is constant on
    {t : t <= a}, a <= inf spt ϱ. *)
Theorem hsys_sphere_omega : exists omega : R -> R,
  [/\ forall t, t <= 1 -> is_measure_subset_integral L1
      `[Num.max t 0, 1] (real_total_integrand rho) (omega t)%:E,
    norm_class_all_orders GS GS (fun _ => True) (omega : R^o -> R^o),
    forall t, has_real_curve_derivative omega t (- rho t),
    forall t, b <= t -> omega t = 0 &
    forall t, t <= a -> omega t = omega 0].
Proof.
have [P [hP hPd]] := hsys_rho_primitive.
have hmax0 (t : R) : 0 <= Num.max t 0.
  by have [h|h] := leP t 0; lra.
have hmaxle (t c : R) : t <= c -> 0 <= c -> Num.max t 0 <= c.
  by move=> h1 h2; have [h|h] := leP t 0; lra.
pose cl (t : R) := Num.min (Num.max t 0) 1.
have hcl1 (t : R) : t <= 1 -> cl t = Num.max t 0.
  by move=> ht; rewrite /cl; apply/min_idPl; apply: hmaxle.
have hcl2 (t : R) : 1 <= t -> cl t = 1.
  move=> ht; rewrite /cl (max_l (le_trans ler01 ht)); exact: min_r.
pose omega t := P 1 - P (cl t).
have h01 : 0 <= (1 : R) <= 1 by rewrite ler01 lexx.
have hmax (t : R) : t <= 1 -> 0 <= Num.max t 0 <= 1.
  by move=> ht; rewrite hmax0 hmaxle.
have hb0 : 0 < b by exact: lt_le_trans ha hab.
have hzero (t : R) : b <= t -> omega t = 0.
  move=> ht; have [h1|h1] := leP 1 t; first by rewrite /omega hcl2 // subrr.
  have ht0 : 0 <= t by apply: le_trans (ltW hb0) ht.
  have em : Num.max t 0 = t by apply/max_idPl.
  rewrite /omega (hcl1 t (ltW h1)) em.
  rewrite (hsys_primitive_flat hP ht0 (ltW h1) (lexx 1)) ?subrr //.
  by move=> s /andP[hs _]; apply: hsys_rho_vanish; right; exact: le_trans ht hs.
have hconst (t : R) : t <= a -> omega t = omega 0.
  move=> ht; have hta1 : t <= 1 by apply: le_trans ht (le_trans hab (ltW hb)).
  rewrite /omega (hcl1 t hta1) (hcl1 0 ler01).
  have em0 : Num.max (0 : R) 0 = 0 by apply/max_idPl.
  rewrite em0; have /andP[hm0 hm1] := hmax t hta1.
  rewrite (hsys_primitive_flat hP (lexx 0) hm0 hm1) //.
  move=> s /andP[_ hs]; apply: hsys_rho_vanish; left.
  by apply: le_trans hs _; apply: hmaxle => //; exact: ltW.
have hderiv (t : R) : has_real_curve_derivative omega t (- rho t).
  have [hta|hta] := ltP t a.
    rewrite hsys_rho_vanish; last by left; exact: ltW.
    rewrite oppr0.
    apply: (@real_derivative_neighbourhood_agreement _ (fun _ => omega 0)
      omega t (a - t)); first by rewrite subr_gt0.
      move=> y; rewrite ltr_norml => /andP[_ hy].
      by rewrite hconst //; lra.
    exact: hsys_constant_derivative.
  have [htb|htb] := ltP b t.
    rewrite hsys_rho_vanish; last by right; exact: ltW.
    rewrite oppr0.
    apply: (@real_derivative_neighbourhood_agreement _ (fun _ => 0)
      omega t (t - b)); first by rewrite subr_gt0.
      move=> y; rewrite ltr_norml => /andP[hy _].
      by rewrite hzero //; lra.
    exact: hsys_constant_derivative.
  have ht0 : 0 < t := lt_le_trans ha hta.
  have ht1 : t < 1 := le_lt_trans htb hb.
  have hd := has_real_curve_derivative_subtract
    (hsys_constant_derivative (P 1) t) (hPd t (andb_true_intro (conj
      (introT idP ht0) (introT idP ht1)))).
  rewrite sub0r in hd.
  have hag y : 0 <= y -> y <= 1 -> P 1 - P y = omega y.
    by move=> hy0 hy1; rewrite /omega hcl1 // max_l.
  exact: (@real_derivative_segment_interior_agreement _
    (fun y => P 1 - P y) omega 0 1 t (- rho t) hag ht0 ht1).1 hd.
exists omega; split=> //.
- move=> t ht; have hm := hmax t ht.
  have hd := lebesgue_segment_integral_finite_difference (andP hm).1
    (andP hm).2 (hP _ hm) (hP 1 h01).
  apply/hsys_subset_integral_ext.
  by rewrite /omega hcl1.
- apply: (scalar_primitive_of_smooth_density_smooth (psi := fun t => - rho t)).
    move=> k; have h := norm_class_scale (-1) (hrho k).
    apply: (norm_class_domain_agreement _ h) => x _.
    by rewrite scaleN1r.
  move=> t _; exact: real_curve_derivative_full_differential (hderiv t).
Qed.

(** Source for [hsys_omega_bounded]: ω is continuous
    ([real_derivative_continuous_at]), hence bounded on the segment
    [a, b] ([continuous_positive_segment_bound]); ω = ω(a) on
    {t : t <= a} and ω = 0 on {t : t >= b}. *)
Lemma hsys_omega_bounded (omega : R -> R) :
  (forall t, has_real_curve_derivative omega t (- rho t)) ->
  (forall t, b <= t -> omega t = 0) ->
  (forall t, t <= a -> omega t = omega 0) ->
  exists M : R, 0 < M /\ forall t, `|omega t| <= M.
Proof.
move=> hd hz hc.
have hcont : continuous (fun t : real_line_metric R =>
    (omega t : real_line_metric R)).
  move=> t; exact: real_derivative_continuous_at (hd t).
have [M [hM hMb]] := continuous_positive_segment_bound a b hcont.
exists M; split=> // t.
have [hta|hta] := leP t a.
  rewrite hc // -(hc a (lexx a)); apply: hMb; by rewrite lexx hab.
have [htb|htb] := leP b t; first by rewrite hz // normr0 ltW.
by apply: hMb; rewrite !ltW.
Qed.

End Omega.
