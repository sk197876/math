(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 4.4 (lem:ode): general tools for the passage s -> tau in
    4.4(1) and for the combination of 4.4(2) with 4.4(3). Limits are the
    punctured limits of the derivative in Federer 2.9.19; integrals are
    the subset integrals of Federer 2.4.10. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring lra.
From Federer Require Import RealCurveDerivativeUP PuncturedRealLinearLimits
  RealCurveDerivativeLaws RealDerivativeOrder PartialFunctionUP
  PartialFunctionBasic PartialFunctionPostcomposition ExtendedRealOrderTopology
  MeasureUP MeasureSplit MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralComparison MeasureSubsetIntegral MeasureSubsetIntegralScale
  MeasureUpperIntegralScale MeasureIntegralGraphEquivalence
  CharacteristicFunctionUP CharacteristicSubsetIntegral SummableRealFunctionUP
  PartialExtendedOrderLoci PartialZeroExtension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LimitTools.
Variable R : realType.

(** Source for [hsys_punctured_limit_null_mul]: Kolasiński (2026), proof
    of 4.4, letting s -> tau: the product of two functions tending to 0
    tends to 0, for the punctured limits of Federer 2.9.19, p. 163.
    Supporting lemma. *)
Lemma hsys_punctured_limit_null_mul (u w : R -> R) :
  punctured_real_limit u 0 -> punctured_real_limit w 0 ->
  punctured_real_limit (fun h => u h * w h) 0.
Proof.
move=> hu hw e he.
have [d1 [hd1 h1]] := hu 1 ltr01.
have [d2 [hd2 h2]] := hw e he.
exists (Num.min d1 d2); split; first by rewrite lt_min hd1.
move=> h /andP[hh0 hhd]; rewrite lt_min in hhd; case/andP: hhd => hhd1 hhd2.
have hu1 := h1 h (introT andP (conj hh0 hhd1)).
have hw1 := h2 h (introT andP (conj hh0 hhd2)).
rewrite subr0 in hu1; rewrite subr0 in hw1; rewrite /= subr0 normrM -[e]mul1r.
exact: ltr_pM (normr_ge0 _) (normr_ge0 _) hu1 hw1.
Qed.

(** Source for [hsys_punctured_limit_mul]: Kolasiński (2026), proof of
    4.4, letting s -> tau: limits of products, for the punctured limits of
    Federer 2.9.19, p. 163. Supporting lemma. *)
Lemma hsys_punctured_limit_mul (u w : R -> R) a b :
  punctured_real_limit u a -> punctured_real_limit w b ->
  punctured_real_limit (fun h => u h * w h) (a * b).
Proof.
move=> hu hw.
have hu0 : punctured_real_limit (fun h => u h - a) 0.
  by rewrite -(subrr a); exact: punctured_real_limit_subtract hu
    (punctured_real_constant_limit a).
have hw0 : punctured_real_limit (fun h => w h - b) 0.
  by rewrite -(subrr b); exact: punctured_real_limit_subtract hw
    (punctured_real_constant_limit b).
have h1 := hsys_punctured_limit_null_mul hu0 hw0.
have h2 := punctured_real_limit_scale a hw0.
have h3 := punctured_real_limit_scale b hu0.
have h4 := punctured_real_limit_add (punctured_real_limit_add h1 h2) h3.
have h5 := punctured_real_limit_add h4 (punctured_real_constant_limit (a * b)).
rewrite !mulr0 !addr0 add0r in h5.
apply: punctured_real_limit_congr h5 => h _; ring.
Qed.

(** Source for [hsys_derivative_continuous]: Kolasiński (2026), proof of
    4.4: "f is continuous at tau" where the derivative exists; a function
    with a derivative at x (Federer 2.9.19, p. 163) is continuous at x.
    Supporting lemma. *)
Lemma hsys_derivative_continuous (g : R -> R) x v :
  has_real_curve_derivative g x v ->
  punctured_real_limit (fun h => g (x + h)) (g x).
Proof.
move=> hg.
have hid : punctured_real_limit (fun h : R => h) 0.
  move=> e he; exists e; split=> // h /andP[_ hh].
  by rewrite subr0.
have h1 := hsys_punctured_limit_mul hid hg.
have h2 := punctured_real_limit_add h1 (punctured_real_constant_limit (g x)).
rewrite mul0r add0r in h2.
apply: punctured_real_limit_congr h2 => h hh.
by rewrite mulrC divfK // subrK.
Qed.

(** Source for [hsys_punctured_limit_lower]: Kolasiński (2026), proof of
    4.4, letting s decrease to tau: a lower bound of u(h) for 0 < h < d
    is a lower bound of the punctured limit of u at 0 (Federer 2.9.19, p.
    163). Supporting lemma. *)
Lemma hsys_punctured_limit_lower (u : R -> R) a k :
  punctured_real_limit u a ->
  (exists d, 0 < d /\ forall h, 0 < h -> h < d -> k <= u h) -> k <= a.
Proof.
move=> hu [d [hd hk]]; rewrite leNgt; apply/negP => hak.
have hka : 0 < k - a by rewrite subr_gt0.
have [d1 [hd1 h1]] := hu (k - a) hka.
pose h := Num.min d d1 / 2.
have hm : 0 < Num.min d d1 by rewrite lt_min hd hd1.
have hh : 0 < h by rewrite divr_gt0.
have hhm : h < Num.min d d1 by rewrite /h; lra.
rewrite lt_min in hhm; case/andP: hhm => hhd hhd1.
have hkh := hk h hh hhd.
have hn : 0 < `|h| < d1 by rewrite gtr0_norm // hh hhd1.
have := h1 h hn; rewrite ltr_norml => /andP[_ hup].
by move: hkh hup; lra.
Qed.

(** Source for [hsys_monotone_derivative_ge0]: Kolasiński (2026), proof of
    4.4: the derivative of a non-decreasing function is non-negative
    wherever it exists, so that F' = |F'| in the integral of Federer
    2.9.19, pp. 164-165. Supporting lemma. *)
Lemma hsys_monotone_derivative_ge0 (g : R -> R) x v :
  (forall a b, a <= b -> g a <= g b) -> has_real_curve_derivative g x v ->
  0 <= v.
Proof.
move=> hg hd.
apply: (punctured_real_limit_order (punctured_real_constant_limit 0) hd).
move=> h hh; case: (ltP 0 h) => h0.
  apply: divr_ge0; last exact: ltW.
  by rewrite subr_ge0; apply: hg; rewrite lerDl ltW.
have hneg : h < 0 by rewrite lt_neqAle hh h0.
apply: mulr_le0; last by rewrite invr_le0 ltW.
by rewrite subr_le0; apply: hg; rewrite gerDl ltW.
Qed.

End LimitTools.

Section IntegralTools.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis hm : is_measure mu.

(** Source for [hsys_subset_integral_constant]: Kolasiński (2026), proof of
    4.4, combination of 4.4(2) and 4.4(3): the integral of a constant k > 0
    over a measurable set A with mu(A) = m < infinity is k m, by Federer
    2.4.10, p. 85, and the integral of a characteristic function.
    Supporting lemma. *)
Lemma hsys_subset_integral_constant (A : set X) (m k : R) :
  measure_measurable mu A -> mu A = m%:E -> 0 < k ->
  is_measure_subset_integral mu A (real_total_integrand (fun _ : X => k))
    (k * m)%:E.
Proof.
move=> hA hAm hk.
have hc : is_characteristic_function setT (fun _ : X => 1 : R).
  by split=> x hx //; exfalso; exact: hx I.
have h1 :=
  characteristic_subset_integral hm hA (measure_measurable_whole hm) hc.
rewrite setIT hAm in h1.
have h2 := measure_subset_integral_positive_scale hm hk h1.
rewrite /is_measure_subset_integral in h2 *.
rewrite EFinM; apply: measure_integral_graph_equivalent h2 => x y.
have hg : partial_function_graph
    (partial_extended_function_scale k (real_total_integrand (fun=> 1))) x y <->
    partial_function_graph (real_total_integrand (fun=> k)) x y.
  rewrite real_total_integrand_graph; split.
    by move=> [z [/real_total_integrand_graph <- <-]]; rewrite -EFinM mulr1.
  move=> <-; exists 1%:E; split; first exact/real_total_integrand_graph.
  by rewrite -EFinM mulr1.
by rewrite !partial_function_zero_extension_graph hg.
Qed.

(** Source for [hsys_subset_integral_lower]: Kolasiński (2026), proof of
    4.4, combination of 4.4(2) and 4.4(3): if f(x) >= k for mu almost all
    x in A, then the integral of k over A is at most that of f, by Federer
    2.4.4(5), p. 82, applied to the zero extensions of 2.4.10, p. 85.
    Supporting lemma. *)
Lemma hsys_subset_integral_lower (A : set X) f (k : R) a b :
  is_measure_subset_integral mu A (real_total_integrand (fun _ : X => k)) a ->
  is_measure_subset_integral mu A f b ->
  measure_almost_everywhere_on mu A
    [set x | exists y, partial_function_graph f x y /\ (k%:E <= y)%E] ->
  (a <= b)%E.
Proof.
move=> ha hb hae; apply: (measure_integral_monotone hm ha hb).
apply: (measure_null_subset hm _ hae) => x hx.
have hAx : A x.
  apply: contrapT => hAx; apply: hx; exists 0%E, 0%E; split.
    exact/partial_function_zero_extension_off.
  by split=> //; exact/partial_function_zero_extension_off.
split=> // -[y [hy hky]]; apply: hx; exists k%:E, y; split.
  rewrite partial_function_zero_extension_graph; left; split=> //.
  exact/real_total_integrand_graph.
by split=> //; rewrite partial_function_zero_extension_graph; left.
Qed.

End IntegralTools.
