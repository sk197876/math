(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.6 (lem:sphere), second paragraph: "The function mapping
    t ∈ J onto Σ_t(Dg) - τ_t(g) is bounded and continuous." The
    boundedness is part of the first part of 3.6 (HsysSphereTest*.v);
    this file proves the continuity.

    Σ_t(F) and τ_t(g) are integrals over U(0, t) of fixed L^n ⌞ U
    summable functions Φ (3.4(2), [hsys_3_4_2_Sigma], [hsys_3_4_2_tau]
    with ρ = 1). For 0 < s <= t <= 1,

      |∫_{U(0,t)} Φ dL^n - ∫_{U(0,s)} Φ dL^n|
        <= ∫_{U(0,t) ∖ U(0,s)} |Φ| dL^n,

    and L^n(U(0,t) ∖ U(0,s)) = α(n)(t^n - s^n) (Federer 2.7.16, p. 135).
    The absolute continuity of the integral (Federer 2.4.11, p. 85,
    [measure_integral_absolute_continuity]) yields the continuity of
    [t ↦ ∫_{U(0,t)} Φ dL^n] on J. The manuscript gives no argument for
    the continuity; the one used here is recorded in docs/divergences.md. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
From mathcomp Require Import lra.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP HilbertFormCompactness InnerMetric HomInner
  EuclideanHomInnerCharts ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialZeroExtension PartialZeroExtensionLaws
  PartialAbsolutePartsGraph SubsetAbsoluteIntegral MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction MeasureFiniteClosure
  MeasurableFunctionUP MeasurableGraphEquivalence
  RestrictedFunctionMeasurability MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  RestrictedIntegralIdentity MeasureIntegralAbsolute
  MeasureIntegralAbsoluteContinuity SummableRealFunctionUP
  SummableRealArithmetic VectorDaniellPairingMeasurability
  FiniteBorelProductRestriction BorelRegularMeasureUP TopologicalBorel
  BorelFunctionUP
  EuclideanLebesgueDimensions EuclideanBallVolume.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysCompactMaps HsysC1c HsysPushSetting HsysPushBounds HsysPushSummable
  HsysSphereValues HsysSpherePolar HsysSphereIntegrand.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BallIntegralContinuity.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation B r := (hsys_ball 0 r : set T).
Local Notation U := (hsys_ball 0 1 : set T).
Local Notation alpha := (euclidean_unit_ball_volume R n).

(** Source for [hLm]: Federer 2.6.5, pp. 119–120: L^n is a measure. *)
Let hLm : is_measure Leb := euclidean_lebesgue_is_measure R n.

(** Source for [hsys_ball_integral]: Kolasiński (2026), 3.3: the
    integral ∫_{U(0,t)} Φ dL^n, as the upper integral of Federer 2.4.2,
    p. 81, with respect to L^n ⌞ U(0, t); Σ_t and τ_t are of this form. *)
Definition hsys_ball_integral (Phi : X -> R) (t : R) : R :=
  fine (measure_upper_integral (measure_restrict Leb (B t))
    (real_total_integrand Phi)).

(** Source for [hsys_ball_subset]: U(0, s) ⊆ U(0, t) for s <= t. *)
Lemma hsys_ball_subset (s t : R) : s <= t -> B s `<=` B t.
Proof. by move=> hst x; rewrite /hsys_ball /= => h; exact: lt_le_trans hst. Qed.

(** Source for [hsys_annulus_measure]: Federer 2.7.16, p. 135, and
    Carathéodory's criterion 2.1.2, p. 54: for 0 < s <= t,
    L^n(U(0,t) ∖ U(0,s)) = α(n)(t^n - s^n). *)
Lemma hsys_annulus_measure (s t : R) : 0 < s -> s <= t ->
  Leb (B t `\` B s) = (alpha * (t ^+ n - s ^+ n))%:E.
Proof.
move=> hs hst.
have ht := lt_le_trans hs hst.
have hsplit := hsys_ball_lebesgue_measurable (n := n) s (B t).
have hI : B t `&` B s = B s.
  apply/seteqP; split=> [x []//|x hx]; split=> //.
  exact: hsys_ball_subset hx.
rewrite hI (hsys_ball_lebesgue_finite n ht) (hsys_ball_lebesgue_finite n hs)
  in hsplit.
have hfin : Leb (B t `\` B s) \is a fin_num.
  rewrite ge0_fin_numE ?(measure_nonnegative hLm) //.
  apply: le_lt_trans (measure_mono hLm (@subDsetl _ _ _)) _.
  by rewrite (hsys_ball_lebesgue_finite n ht) ltry.
move: hfin hsplit; case: (Leb (B t `\` B s)) => // c _ /eqP.
rewrite -EFinD eqe => /eqP h.
by rewrite mulrBr h; congr (_%:E); lra.
Qed.

Variables (Phi : X -> R) (a : R).
Hypothesis hPhi : is_measure_integral (measure_restrict Leb U)
  (real_total_integrand Phi) a%:E.

Local Notation Phit t := (fun x : X => if `[< B t x >] then Phi x else 0).

(** Source for [hsys_ball_integral_total]: Federer 2.4.9, p. 84, and
    2.4.10, p. 85: for t <= 1, Φ is L^n ⌞ U(0, t) summable, and its
    integral ∫_{U(0,t)} Φ dL^n is the L^n integral of the function equal
    to Φ on U(0, t) and to 0 elsewhere. *)
Lemma hsys_ball_integral_total (t : R) : t <= 1 ->
  is_measure_integral (measure_restrict Leb (B t)) (real_total_integrand Phi)
    (hsys_ball_integral Phi t)%:E /\
  is_measure_integral Leb (real_total_integrand (Phit t))
    (hsys_ball_integral Phi t)%:E.
Proof.
move=> ht.
have hsub : B t `<=` U := hsys_ball_subset ht.
have h1 := (restricted_integral_zero_extension_iff hLm _ _
  (hsys_ball_lebesgue_measurable (n := n) 1)).1 hPhi.
have h1' : is_measure_integral Leb (real_total_integrand (Phit 1)) a%:E.
  exact: (measure_integral_graph_equivalent (hsys_zero_extension_total U Phi)).
have [b hb] := summable_real_absolute hLm (ex_intro _ a h1').
have hmt : is_measure_measurable_function Leb (real_total_integrand (Phit t)).
  have hm := measurable_function_for_restricted_measure
    (measure_restrict_is_measure hLm U) (B t) hPhi.1.
  rewrite (measure_restrict_nested_subset Leb hsub) in hm.
  have hz := restricted_measurable_zero_extension hLm
    (0 : extended_real_line R) (hsys_ball_lebesgue_measurable (n := n) t) hm.
  exact: (measurable_function_graph_equivalent
    (hsys_zero_extension_total (B t) Phi) hz).
have hle x : `|Phit t x| <= `|Phit 1 x|.
  case: asboolP => hx; last by rewrite normr0.
  by case: asboolP => // hx1; exfalso; exact: hx1 (hsub x hx).
have [c [hc _]] := real_total_dominated_integral hLm hmt hb hle.
have hcr : is_measure_integral (measure_restrict Leb (B t))
    (real_total_integrand Phi) c%:E.
  apply: (restricted_integral_zero_extension_iff hLm _ _
    (hsys_ball_lebesgue_measurable (n := n) t)).2.
  apply: (measure_integral_graph_equivalent _ hc) => x y.
  by rewrite hsys_zero_extension_total.
by rewrite /hsys_ball_integral (hsys_upper_integral_value hcr).
Qed.

(** Source for [hsys_absolute_total_graph]: Federer 2.4.11, p. 85: the
    absolute value of the total function f, as a partial function into
    the extended real line, is the total function |f|. *)
Lemma hsys_absolute_total_graph (f : X -> R) x y :
  partial_function_graph
    (partial_extended_function_absolute_value (real_total_integrand f)) x y <->
  partial_function_graph (real_total_integrand (fun z => `|f z|)) x y.
Proof.
rewrite real_total_integrand_graph; split.
  by move=> [z [/real_total_integrand_graph <- <-]].
move=> <-; exists (f x)%:E; split=> //.
exact/real_total_integrand_graph.
Qed.

(** Source for [hsys_ball_integral_increment]: Federer 2.4.11, p. 85
    (absolute continuity of the integral), with 2.4.4(5), p. 82: for
    every ε > 0 there is δ > 0 such that
    |∫_{U(0,t)} Φ - ∫_{U(0,s)} Φ| < ε whenever 0 < s <= t <= 1 and
    L^n(U(0,t) ∖ U(0,s)) <= δ. *)
Lemma hsys_ball_integral_increment (e : R) : 0 < e ->
  exists d : R, 0 < d /\ forall s t : R, 0 < s -> s <= t -> t <= 1 ->
    (Leb (B t `\` B s) <= d%:E)%E ->
    `|hsys_ball_integral Phi t - hsys_ball_integral Phi s| < e.
Proof.
move=> he.
have h1 := (hsys_ball_integral_total (lexx 1)).2.
have [d [hd hac]] := measure_integral_absolute_continuity hLm
  (ex_intro _ (hsys_ball_integral Phi 1) h1) he.
exists d; split=> // s t hs hst ht hA.
have [_ hIt] := hsys_ball_integral_total ht.
have [_ hIs] := hsys_ball_integral_total (le_trans hst ht).
have hD := real_total_integral_subtract hLm hIt hIs.
have [b [hb hab]] := measure_integral_absolute_bound hLm hD.
have hb' := measure_integral_graph_equivalent
  (hsys_absolute_total_graph (fun x => Phit t x - Phit s x)) hb.
have hAm : measure_measurable Leb (B t `\` B s).
  exact: measure_measurable_difference hLm _ _
    (hsys_ball_lebesgue_measurable (n := n) t)
    (hsys_ball_lebesgue_measurable (n := n) s).
have [c [hc hce]] := hac _ hAm hA.
have hsub := hsys_ball_subset hst.
have hsub1 := hsys_ball_subset ht.
have hc' : is_measure_integral Leb
    (real_total_integrand (fun x => `|Phit t x - Phit s x|)) c%:E.
  apply: (measure_integral_graph_equivalent _ hc) => x y.
  rewrite partial_function_zero_extension_graph hsys_absolute_total_graph.
  rewrite !real_total_integrand_graph.
  case: (asboolP (B t x)) => hxt; case: (asboolP (B s x)) => hxs.
  - rewrite subrr normr0; split.
      by case=> [[[_ /(_ hxs) []]]|[_ ->]].
    by move=> <-; right; split=> // [[_ /(_ hxs) []]].
  - rewrite subr0; case: asboolP => [_|hx1]; last first.
      by exfalso; exact: hx1 (hsub1 _ hxt).
    split; last by move=> <-; left.
    by case=> [[_ ->]|[hn _]] //; exfalso; exact: hn (conj hxt hxs).
  - by exfalso; exact: hxt (hsub _ hxs).
  - rewrite subrr normr0; split.
      by case=> [[[/hxt []]]|[_ ->]].
    by move=> <-; right; split=> // [[/hxt []]].
have hbc := measure_integral_unique hb' hc'.
rewrite hbc lee_fin in hab.
exact: le_lt_trans hab hce.
Qed.

(** Source for [hsys_power_increment]: |t^n - s^n| <= n |t - s| for
    s, t ∈ [0, 1] (mathcomp [subrXX]). *)
Lemma hsys_power_increment (s t : R) : 0 <= s <= 1 -> 0 <= t <= 1 ->
  `|t ^+ n - s ^+ n| <= n%:R * `|t - s|.
Proof.
move=> /andP[hs0 hs1] /andP[ht0 ht1].
rewrite subrXX normrM mulrC; apply: ler_wpM2r; first exact: normr_ge0.
apply: le_trans (ler_norm_sum _ _ _) _.
have -> : n%:R = \sum_(i < n) (1 : R) by rewrite sumr_const card_ord.
apply: ler_sum => i _.
rewrite normrM !ger0_norm ?exprn_ge0 //.
by apply: mulr_ile1; rewrite ?exprn_ge0 ?exprn_ile1.
Qed.

(** Source for [hsys_ball_integral_continuous]: Kolasiński (2026), proof
    of 3.6, second paragraph: the function [t ↦ ∫_{U(0,t)} Φ dL^n] is
    continuous on J = {t : 0 < t < 1}, for Φ L^n ⌞ U summable. *)
Theorem hsys_ball_integral_continuous (t0 : R) : 0 < t0 < 1 ->
  {for t0, continuous (hsys_ball_integral Phi : R^o -> R^o)}.
Proof.
move=> /andP[ht0 ht1]; apply/cvgrPdist_lt => e he.
have [d [hd hinc]] := hsys_ball_integral_increment he.
have halpha : 0 <= alpha.
  by have [_ /ltW] := euclidean_unit_ball_volumeE R n.
pose r := Num.min (Num.min t0 (1 - t0)) (d / (alpha * n%:R + 1)).
have hc : 0 < alpha * n%:R + 1 by apply: ltr_wpDl; rewrite ?mulr_ge0.
have hr : 0 < r.
  by rewrite !lt_min ht0 subr_gt0 ht1 divr_gt0.
rewrite nearE; exists r => // t /= ht.
rewrite /ball_ /= in ht.
have htr : `|t0 - t| < t0 /\ `|t0 - t| < 1 - t0 /\
    `|t0 - t| < d / (alpha * n%:R + 1).
  by move: ht; rewrite !lt_min => /andP[/andP[-> ->] ->].
have [h1 [h2 h3]] := htr.
have htJ : 0 < t < 1.
  move: h1 h2; rewrite !ltr_norml => /andP[_ ?] /andP[? _].
  by apply/andP; split; lra.
have hpow : alpha * `|t ^+ n - t0 ^+ n| <= d.
  have hb := @hsys_power_increment t0 t.
  apply: le_trans (ler_wpM2l halpha (hb _ _)) _.
  - by apply/andP; split; [exact: ltW|exact: ltW].
  - by case/andP: htJ => ? ?; apply/andP; split; [exact: ltW|exact: ltW].
  rewrite distrC in h3.
  apply: le_trans (ler_wpM2l halpha (ler_wpM2l (ler0n _ _) (ltW h3))) _.
  rewrite !mulrA ler_pdivrMr // mulrDr mulr1 [d * _]mulrC lerDl.
  exact: ltW.
case/andP: htJ => htp htq.
have [hle|hle] := lerP t t0.
  have := hinc t t0 htp hle (ltW ht1).
  rewrite (hsys_annulus_measure htp hle) lee_fin; apply.
  apply: le_trans _ hpow; rewrite distrC.
  exact: (ler_wpM2l halpha (ler_norm (t0 ^+ n - t ^+ n))).
rewrite distrC.
have := hinc t0 t ht0 (ltW hle) (ltW htq).
rewrite (hsys_annulus_measure ht0 (ltW hle)) lee_fin; apply.
apply: le_trans _ hpow.
exact: (ler_wpM2l halpha (ler_norm (t ^+ n - t0 ^+ n))).
Qed.

End BallIntegralContinuity.

Section SigmaTauContinuity.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).

Variables (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z).
Hypothesis hn2 : (2 <= n)%N.
Hypothesis hW : hsys_weak_solution h H u Du.
Hypothesis hu : is_borel_function (u : T -> TZ).
Hypothesis hDu : is_borel_function (Du : T -> HXZ).

(** Source for [hsys_Sigma_tau_continuous]: Kolasiński (2026), proof of
    3.6, second paragraph: the function mapping t ∈ J onto
    Σ_t(Dg) - τ_t(g) is continuous. By 3.4(2) with ρ = 1 (and 3.1), the
    integrands of Σ_t(Dg) and τ_t(g) are L^n ⌞ U summable; the
    continuity follows from [hsys_ball_integral_continuous]. *)
Theorem hsys_Sigma_tau_continuous (g : Z -> Z) (Dg : Z -> Hom Z Z)
    (t0 : R) :
  hsys_C1c g Dg -> 0 < t0 < 1 ->
  {for t0, continuous ((fun t => hsys_Sigma_value u Du t Dg -
    hsys_tau_value H u Du t g) : R^o -> R^o)}.
Proof.
move=> hg ht0.
have hn : (0 < n)%N by exact: ltnW hn2.
have hP := hsys_push_hypotheses_of_weak_solution hn hW hu hDu (lexx 1).
have [hS _] := hsys_3_4_2_Sigma hP hn2
  (hsys_C1c_differential_compact_map hg).
have [hT _] := hsys_3_4_2_tau hP hn2 hW.1 (hsys_C1c_compact_map hg).
apply: cvgB.
  exact: (hsys_ball_integral_continuous hS ht0).
exact: (hsys_ball_integral_continuous hT ht0).
Qed.

End SigmaTauContinuity.
