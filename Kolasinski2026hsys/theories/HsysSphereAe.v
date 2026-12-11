(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.6 (lem:sphere), second paragraph: the identity
    3.6(sphere:ae),

      Σ_t(Dg) = τ_t(g) + f_g(t)   for L^1 almost all t ∈ J,

    for g ∈ C^1_c(R^{n+1}, R^{n+1}), where

      f_g(t) = ∫_{∂U(0,t)} |Du(x)|^{n-2} g(u(x)) • Du(x)(|x|^{-1} x)
                 dH^{n-1} x.

    The deduction follows the text: |Du|^{n-1} is L^n ⌞ U summable since
    U is bounded; by the integration in polar coordinates (Federer
    3.2.13, p. 251, [hsys_polar_ball]) f_g is L^1 ⌞ J summable and the
    right-hand side of 3.6(1) equals ∫_J ϱ f_g dL^1; the function
    [t ↦ Σ_t(Dg) - τ_t(g)] is bounded and continuous on J; hence 3.6(1)
    shows that the regularisations of [t ↦ Σ_t(Dg) - τ_t(g) - f_g(t)]
    vanish, and Lemma 7.2 of Gilbarg and Trudinger yields (sphere:ae)
    ([hsys_gt_7_2_interval]).

    The first part of 3.6 (3.6(1) and the boundedness of
    [t ↦ Σ_t(Dg) - τ_t(g)]) enters as the hypotheses
    [hsys_3_6_test_statement] and [hsys_3_6_test_bounded_statement]. In
    the formalisation f_g(t) is the total function
    [hsys_sphere_integral] of the integrand [hsys_sphere_integrand]
    with v = u; it is β_t(g) of HsysSphereValues.v with v = u
    ([hsys_beta_sphere_integral]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology num_normedtype.
From mathcomp Require Import lra.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP HilbertFormCompactness InnerMetric HomInner
  EuclideanHomInnerCharts ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialZeroExtension MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction MeasurableFunctionUP
  MeasurableGraphEquivalence RestrictedFunctionMeasurability
  MeasureStepIntegralIdentification MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureIntegralAlmostEquality RestrictedIntegralIdentity
  SummableRealFunctionUP SummableRealArithmetic FiniteMeasureBoundedNorm
  VectorDaniellPairingMeasurability AdmissibleDeformationRectifiableRestriction
  BorelRegularMeasureUP TopologicalBorel BorelFunctionUP RealOpenIntervals
  EllipticModulusMeasurability EuclideanLebesgueDimensions
  EuclideanBallVolume LebesgueScalarMeasure LebesgueIntervalCharacteristics
  HausdorffMeasure EuclideanSphereMeasurable NormRegularity.
From Kolasinski2026 Require Import HsysNotation HsysNotationFacts
  HsysWeakSolution HsysCompactMaps HsysC1c HsysPushSetting HsysPushBounds
  HsysPushSummable HsysSphereValues HsysSphereTestStatement HsysSpherePolar
  HsysSphereIntegrand HsysSphereContinuity HsysSphereRegularise.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BoundedSummable.
Variables (R : realType) (T : choiceType) (mu : set T -> \bar R).
Hypothesis hm : is_measure mu.

(** Source for [hsys_almost_on_restrict]: Federer 2.3.1, p. 72: a
    property holding μ almost everywhere on A holds μ ⌞ A almost
    everywhere. *)
Lemma hsys_almost_on_restrict (A P : set T) :
  measure_almost_everywhere_on mu A P ->
  measure_almost_everywhere (measure_restrict mu A) P.
Proof.
by rewrite /measure_almost_everywhere_on /measure_almost_everywhere
  /measure_restrict setDE.
Qed.

(** Source for [hsys_bounded_restricted_summable]: Federer 2.4.9, p. 84,
    and 2.4.4(5), p. 82: a μ ⌞ A measurable function bounded on A is
    μ ⌞ A summable if μ(A) < ∞. *)
Lemma hsys_bounded_restricted_summable (A : set T) (f : T -> R) (c m : R) :
  measure_measurable mu A -> mu A = m%:E ->
  is_measure_measurable_function (measure_restrict mu A)
    (real_total_integrand f) ->
  (forall x, A x -> `|f x| <= c) ->
  exists b : R,
    is_measure_integral (measure_restrict mu A) (real_total_integrand f) b%:E.
Proof.
move=> hA hmass hf hc.
have hmF : is_measure_measurable_function mu
    (real_total_integrand (fun x => if `[< A x >] then f x else 0)).
  have hz := restricted_measurable_zero_extension hm
    (0 : extended_real_line R) hA hf.
  exact: (measurable_function_graph_equivalent
    (hsys_zero_extension_total A f) hz).
have hmA : measure_restrict mu A setT = m%:E.
  by rewrite /measure_restrict ?setTI ?setIT.
have hC0 := finite_measure_constant_integral
  (measure_restrict_is_measure hm A) c hmA.
have hC1 : is_measure_integral (measure_restrict mu A)
    (real_total_integrand (fun _ => c)) (c * m)%:E.
  apply: (measure_integral_graph_equivalent _ hC0) => x y.
  by rewrite real_total_integrand_graph.
have hC2 := (restricted_integral_zero_extension_iff hm _ _ hA).1 hC1.
have hC : is_measure_integral mu
    (real_total_integrand (fun x => if `[< A x >] then c else 0)) (c * m)%:E.
  exact: (measure_integral_graph_equivalent
    (hsys_zero_extension_total A (fun _ => c))).
have hle x : `|if `[< A x >] then f x else 0| <=
    (if `[< A x >] then c else 0).
  by case: asboolP => hx; [exact: hc|rewrite normr0].
have [b [hb _]] := real_total_dominated_integral hm hmF hC hle.
exists b; apply: (restricted_integral_zero_extension_iff hm _ _ hA).2.
apply: (measure_integral_graph_equivalent _ hb) => x y.
by rewrite hsys_zero_extension_total.
Qed.

End BoundedSummable.

Section SphereAe.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation HM := (@hausdorff_measure R T (n - 1)).
Local Notation U := (hsys_ball 0 1 : set T).
Local Notation J := (@hsys_interval_J R).
Local Notation GS := (@scalar_absolute_value_norm R).

Variables (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z).
Hypothesis hn2 : (2 <= n)%N.
Hypothesis hh : 0 <= h.
Hypothesis hW : hsys_weak_solution h H u Du.
Hypothesis hu : is_borel_function (u : T -> TZ).
Hypothesis hDu : is_borel_function (Du : T -> HXZ).

(** Source for [hn]: 0 < n, since 2 <= n (3.1). *)
Let hn : (0 < n)%N := ltnW hn2.
(** Source for [hLm]: Federer 2.6.5, pp. 119–120: L^n is a measure. *)
Let hLm : is_measure Leb := euclidean_lebesgue_is_measure R n.
(** Source for [hlam]: Federer 2.1.2, p. 54: L^n ⌞ U(0, 1) is a measure. *)
Let hlam : is_measure (measure_restrict Leb U) :=
  measure_restrict_is_measure hLm U.
(** Source for [hlamr]: Federer 2.6.5, p. 120, and 2.2.3, p. 62:
    L^n ⌞ U(0, 1) is Borel regular ([hsys_lam_borel_regular]). *)
Let hlamr : is_borel_regular_measure (measure_restrict Leb U) :=
  hsys_lam_borel_regular n 1.
(** Source for [hL1m]: Federer 2.5.17, p. 111: L^1 is a measure. *)
Let hL1m : is_measure L1 := lebesgue_scalar_is_measure R.
(** Source for [hL1J]: Federer 2.1.2, p. 54: L^1 ⌞ J is a measure. *)
Let hL1J : is_measure (measure_restrict L1 J) :=
  measure_restrict_is_measure hL1m J.

(** Source for [hsys_ball_hom_norm_pred_summable]: Kolasiński (2026),
    proof of 3.6, second paragraph: "Since U is bounded, |Du|^{n-1} is
    L^n ⌞ U summable." *)
Lemma hsys_ball_hom_norm_pred_summable : exists b : R,
  is_measure_integral (measure_restrict Leb U)
    (real_total_integrand (fun x => hsys_hom_norm (Du x) ^+ n.-1)) b%:E.
Proof.
have hP := hsys_push_hypotheses_of_weak_solution hn hW hu hDu (lexx 1).
have hT : measure_restrict Leb U setT =
    (euclidean_unit_ball_volume R n * 1 ^+ n)%:E.
  rewrite /measure_restrict ?setTI ?setIT.
  exact: hsys_ball_lebesgue_finite ltr01.
exact: (hsys_hom_norm_pred_summable hlam hlamr hn2 hDu hT
  (hsys_push_summable hP)).
Qed.

(** Source for [hsys_sphere_integrand_ball_summable]: Kolasiński (2026),
    proof of 3.6, second paragraph: for g ∈ C^1_c(R^{n+1}, R^{n+1}) the
    integrand of f_g is L^n ⌞ U summable, being bounded by
    sup |g| |Du|^{n-1}. *)
Lemma hsys_sphere_integrand_ball_summable (g : Z -> Z) (Dg : Z -> Hom Z Z) :
  hsys_C1c g Dg -> exists d : R,
  is_measure_integral (measure_restrict Leb U)
    (real_total_integrand (hsys_sphere_integrand Du u g)) d%:E.
Proof.
move=> hg; have [b hb] := hsys_ball_hom_norm_pred_summable.
have [d [hd _]] := hsys_sphere_integrand_summable hlam hlamr hn2 hDu hu
  (hsys_C1c_continuous hg) (hsys_C1c_sup_bound hg) hb.
by exists d.
Qed.

(** Source for [hsys_interval_J_open]: J is open in R. *)
Lemma hsys_interval_J_open : open (J : set (real_line_metric R)).
Proof.
have -> : (J : set (real_line_metric R)) = real_open_interval 0 1.
  apply/seteqP; split=> s /=; first by case/andP.
  by case=> h0 h1; apply/andP.
exact: real_open_interval_open.
Qed.

(** Source for [hsys_interval_J_length]: L^1(J) = 1 (Federer 2.5.17,
    p. 111). *)
Lemma hsys_interval_J_length : L1 J = 1%:E.
Proof.
have -> : (J : set R) = `]0, 1[ by apply/seteqP; split=> s; rewrite /= in_itv.
by rewrite lebesgue_open_interval_length ?ler01 // subr0.
Qed.

(** Source for [hsys_Sigma_tau_summable]: Kolasiński (2026), proof of
    3.6, second paragraph: the function [t ↦ Σ_t(Dg) - τ_t(g)] is
    bounded and continuous on J, hence L^1 ⌞ J summable (Federer 2.3.2,
    2.4.9, and L^1(J) = 1). *)
Lemma hsys_Sigma_tau_summable (g : Z -> Z) (Dg : Z -> Hom Z Z) :
  hsys_3_6_test_bounded_statement R n -> hsys_C1c g Dg ->
  exists c : R, is_measure_integral (measure_restrict L1 J)
    (real_total_integrand (fun t => hsys_Sigma_value u Du t Dg -
      hsys_tau_value H u Du t g)) c%:E.
Proof.
move=> hB hg.
have [c hc] := hB h H u Du g Dg hn2 hh hW hu hDu hg.
have hmeas := @elliptic_locally_continuous_measurable R
  (real_line_metric R) (real_line_metric R) L1 J
  (fun t => hsys_Sigma_value u Du t Dg - hsys_tau_value H u Du t g)
  hL1m (lebesgue_scalar_borel_regular R) hsys_interval_J_open
  (fun t ht => hsys_Sigma_tau_continuous hn2 hW hu hDu hg ht).
have hmeas' := measurable_partial_real_embedding hL1J hmeas.
exact: (hsys_bounded_restricted_summable hL1m
  (@hsys_interval_J_measurable R) hsys_interval_J_length hmeas' hc).
Qed.

(** Source for [hsys_3_6_sphere_ae]: Kolasiński (2026), 3.6(sphere:ae):
    under the standing hypotheses of 3.1, given 3.6(1) and the
    boundedness of [t ↦ Σ_t(Dg) - τ_t(g)] on J (first part of 3.6),
    Σ_t(Dg) = τ_t(g) + f_g(t) for L^1 almost all t ∈ J, whenever
    g ∈ C^1_c(R^{n+1}, R^{n+1}); here f_g(t) = β_t(g) with v = u. *)
Theorem hsys_3_6_sphere_ae (g : Z -> Z) (Dg : Z -> Hom Z Z) :
  hsys_3_6_test_statement R n -> hsys_3_6_test_bounded_statement R n ->
  hsys_C1c g Dg ->
  measure_almost_everywhere_on L1 J [set t | hsys_Sigma_value u Du t Dg =
    hsys_tau_value H u Du t g + hsys_beta_value Du u t g].
Proof.
move=> hT hB hg.
pose G := hsys_sphere_integrand Du u g.
pose sG := hsys_sphere_integral G.
have [d hd] := hsys_sphere_integrand_ball_summable hg.
have [haeG hf] := hsys_polar_ball hn hd.
have [c hc] := hsys_Sigma_tau_summable hB hg.
pose w := fun t => hsys_Sigma_value u Du t Dg - hsys_tau_value H u Du t g -
  sG t.
have hw : summable_real_functions (measure_restrict L1 J) w.
  by exists (c - d); exact: (real_total_integral_subtract hL1J hc hf).
have hvan : forall (rho : R -> R) (a b : R),
    norm_class_all_orders GS GS (fun _ => True) (rho : R^o -> R^o) ->
    0 < a -> a <= b -> b < 1 -> (forall s, ~ (a <= s <= b) -> rho s = 0) ->
    is_measure_integral (measure_restrict L1 J)
      (real_total_integrand (fun s => rho s * w s)) 0%:E.
  move=> rho a b hrho ha hab hb1 hsupp.
  have [A [hA1 hA2]] := hT h H u Du rho a b g Dg hn2 hh hW hu hDu hrho ha hab
    hb1 hsupp hg.
  pose G' := fun x : X => rho (NX x) * G x.
  have hA2' : is_measure_integral (measure_restrict Leb U)
      (real_total_integrand G') A%:E by exact: hA2.
  have [haeG' hf'] := hsys_polar_ball hn hA2'.
  have hsph : measure_almost_everywhere_on L1 J
      [set r | hsys_sphere_integral G' r = rho r * sG r].
    have hboth := measure_almost_everywhere_and hL1m
      ((measure_almost_everywhere_on_implication _ _ _).1 haeG)
      ((measure_almost_everywhere_on_implication _ _ _).1 haeG').
    apply/measure_almost_everywhere_on_implication.
    apply: (measure_almost_everywhere_mono hL1m _ hboth).
    move=> r [h1 h2] hr; have hi1 := h1 hr; have hi2 := h2 hr.
    have hS := hsys_sphere_hausdorff_measurable (n := n) r.
    have hHm : is_measure HM := hausdorff_measure_is_measure _ _.
    have hi3 := real_total_integral_scale
      (measure_restrict_is_measure hHm _) (rho r) hi1.
    have hi4 : is_measure_integral (measure_restrict HM (hsys_sphere r))
        (real_total_integrand G') (rho r * sG r)%:E.
      apply: (measure_integral_almost_equal
        (measure_restrict_is_measure hHm _) hi3).
      apply: (measure_almost_everywhere_mono
        (measure_restrict_is_measure hHm _) _
        (measure_restrict_almost_everywhere_set hHm _)).
      move=> x hx; exists (rho r * G x)%:E; split;
        apply/real_total_integrand_graph => //.
      by rewrite /G' hx.
    exact: hsys_sphere_integral_value hi4.
  have hf2 : is_measure_integral (measure_restrict L1 J)
      (real_total_integrand (fun r => rho r * sG r)) A%:E.
    apply: (measure_integral_almost_equal hL1J hf').
    apply: (measure_almost_everywhere_mono hL1J _
      (hsys_almost_on_restrict hsph)).
    move=> r hr; exists (rho r * sG r)%:E; split;
      apply/real_total_integrand_graph => //.
    by rewrite hr.
  have hD := real_total_integral_subtract hL1J hA1 hf2.
  rewrite subrr in hD.
  apply: (measure_integral_graph_equivalent _ hD) => t y.
  by rewrite !real_total_integrand_graph /w -mulrBr.
have hae := hsys_gt_7_2_interval hw hvan.
have hsub : (J : set R) `\` [set t | hsys_Sigma_value u Du t Dg =
    hsys_tau_value H u Du t g + hsys_beta_value Du u t g] `<=`
    (J : set R) `\` [set s | w s = 0].
  move=> t [ht hnq]; split=> // hwt; apply: hnq.
  rewrite /= hsys_beta_sphere_integral; move: hwt; rewrite /= /w /sG.
  by move=> hwt; lra.
exact: (measure_null_subset hL1m hsub hae).
Qed.

End SphereAe.
