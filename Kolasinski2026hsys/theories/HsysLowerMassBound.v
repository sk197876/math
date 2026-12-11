(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 4.6 (lem:lower-mass), lines 1064–1100 of the manuscript: the
    estimate of ν(g) for |g| <= 1, the estimates of the integrals of θ and
    φ θ over M ∩ U(a, s), and the application of 4.1 (mr:DGPR), which
    give 4.4(ode:hyp) for f(t) = μ_ρ U(a, t):

      f(t) <= Γ_κ n^{-1/2} f(s)^{1/n}
                (2 (s - t)^{-1} (f(s) - f(t)) + h n^{-n/2} f(s)).

    The section fixes the objects of the proof as in
    HsysLowerMassFunctionals.v, together with 0 < t < s, the remaining
    properties of the cut-off φ ([hsys_4_6_cutoff]) and of M, θ and X
    (3.10). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerProductUP InnerProductLaws
  InnerNormInequalities HilbertFormCompactness InnerMetric HomInner
  EuclideanHomInnerCharts OperatorNorm NormDifferentialUP
  NormDifferentialDirectional NormOpenDomainLaws NormClassOneUP
  DifferentialGradientUP ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic MeasureUP MeasureBasic MeasureRestriction
  MeasureFiniteAdditivity MeasurableFunctionUP RestrictedFunctionMeasurability
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralComparison
  SummableRealFunctionUP SummableRealArithmetic RealTotalCharacteristicBounds
  MeasureStepIntegralIdentification TopologicalBorel BorelFunctionBasic
  BorelRegularMeasureUP RadonMeasureUP RadonBorelRegularity HausdorffMeasure
  HausdorffClosedCoverAgreement RectifiableSetUP
  CountablyMeasureRectifiableOperations FunctionLatticeUP
  CompactSupportFunctionUP ContinuousVectorFamily
  CompactContinuousVectorFields MetricClosedBalls
  EuclideanDistributionMeasureContext RealPower RealPowerNaturalHausdorff
  SmoothTestSpaces SmoothTestEvaluation.
From DPGPR Require Import DgprHomNorms DgprSingularValueUP DgprSingularValue
  DgprMainMeasure DgprVarifoldWeight.
From Kolasinski2026 Require Import HsysNotation HsysNotationFacts
  HsysWeakSolution HsysCompactMaps HsysDistortionSet HsysPushSetting
  HsysDaniellRadon HsysPushMeasure HsysPushBounds HsysC1c HsysSphereValues
  HsysRegular HsysStructureIdentities HsysDgpr HsysLowerMassSetup
  HsysLowerMassFunctionals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LowerMassStep.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation hNZZ := (inner_norm_real_norm (hom_inner_productP hZ hZ heZ)).
Local Notation TZ := (inner_metric_space hZ).
Local Notation NTZ := (real_norm_metric_space hNZ).
Local Notation HZZ := (real_norm_metric_space hNZZ).
Local Notation HN := (@hausdorff_measure R TZ n).
Local Notation KH := (@hsys_compact_maps R n.+1 _ _ hNZZ).
Local Notation KV := (@hsys_compact_maps R n.+1 _ _ hNZ).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 n.+1).
Local Notation dotZ := (@euclidean_inner_product R n.+1).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation sqn := (Num.sqrt (n%:R : R)).

Variables (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z).
Variables (R0 kappa rho : R).
Hypothesis hP : hsys_push_hypotheses u Du rho.
Hypothesis hn : (2 <= n)%N.
Hypothesis hH : hsys_coefficient h H.
Hypothesis hh : 0 <= h.
Hypothesis hkappa : sqn ^+ n <= kappa.
Variable v : X -> Z.
Hypothesis hv : hsys_sphere_trace H u Du rho v.
Local Notation mu := (hsys_mu_measure hP).

Variables (M : set TZ) (theta : Z -> R) (Xf : Z -> Hom Z Z).
Hypothesis hMb : borel_set M.
Hypothesis hMfin : (HN M < +oo)%E.
Hypothesis hMr : is_countably_measure_m_rectifiable HN n M.
Hypothesis htheta : forall y, M y -> sqn ^+ n <= theta y.
Hypothesis hthm : is_measure_measurable_function (measure_restrict HN M)
  (real_total_integrand theta).
Hypothesis hXPsi : forall y, M y -> hsys_Psi kappa (Xf y).
Hypothesis hXm : is_measure_measurable_function (measure_restrict HN M)
  (partial_function_total (fun y => (Xf y : HZZ))).
Hypothesis hmuE : forall E : set NTZ, borel_set E ->
  E `<=` [set y | R0 < NZ y] ->
  is_measure_integral (measure_restrict HN ((E : set TZ) `&` M))
    (real_total_integrand theta) (mu E).
Hypothesis hSigma : forall G : Z -> Hom Z Z, KH G ->
  closure [set y : NTZ | G y <> 0] `&` [set y | NZ y <= R0] = set0 ->
  is_measure_integral (measure_restrict HN M)
    (real_total_integrand (fun y => theta y * dotH (G y) (Xf y)))
    (hsys_Sigma_value u Du rho G)%:E.

Variables (a : Z) (t s : R).
Hypothesis ht : 0 < t.
Hypothesis hts : t < s.
Hypothesis haway : forall y, NZ (y - a) < s ->
  ~ hsys_K v rho y /\ R0 < NZ y.
Variables (phi : Z -> R) (Dphi : Z -> Hom Z R^o) (gphi : Z -> Z).
Hypothesis hphi1 : is_norm_class_one_field NZ NS setT phi Dphi.
Hypothesis hgrad : forall y, is_differential_gradient dotZ (Dphi y) (gphi y).
Hypothesis hphi01 : forall y, 0 <= phi y <= 1.
Hypothesis hspt : closure [set y : NTZ | phi y <> 0] `<=`
  [set y | NZ (y - a) < s].
Hypothesis hsptc : compact (closure [set y : NTZ | phi y <> 0]).
Hypothesis hphit : forall y, NZ (y - a) <= t -> phi y = 1.
Hypothesis hgbd : forall y, NZ (gphi y) <= 2 / (s - t).
Hypothesis hg0 : forall y, ~ t < NZ (y - a) < s -> gphi y = 0.

Local Notation nu := (hsys_lower_mass_nu H u Du rho M theta Xf phi gphi).

(** Source for [hmu] and [hmur]: Kolasiński (2026), 3.4: μ_ρ is a
    Radon measure (Federer 2.5.14, p. 108). *)
Let hmu : is_measure mu := hsys_daniell_radon_is_measure _.
Let hmur : is_radon_measure mu := hsys_daniell_radon_radon _.
(** Source for [hHm]: Federer 2.10.1, p. 171: H^n is a measure. *)
Let hHm : is_measure HN := hausdorff_measure_is_measure TZ n.

(** Source for [hsys_lower_mass_f]: Kolasiński (2026), proof of 4.6,
    f(r) = μ_ρ U(a, r); μ_ρ is finite (3.4), and f(r) is the real number
    μ_ρ U(a, r). *)
Definition hsys_lower_mass_f (r : R) : R :=
  fine (mu [set y : NTZ | NZ (y - a) < r]).
Local Notation f := hsys_lower_mass_f.

(** Source for [hsys_lower_mass_mu_measurable]: Federer 2.2.3, p. 61,
    and 2.2.5, p. 61: Borel sets are μ_ρ measurable, μ_ρ being a Radon
    measure. *)
Lemma hsys_lower_mass_mu_measurable (E : set NTZ) : borel_set E ->
  measure_measurable mu E.
Proof.
exact: (borel_regular_borel_measurable hmu (radon_borel_regular hmu hmur)).
Qed.

(** Source for [hsys_lower_mass_mu_fine]: Kolasiński (2026), 3.4:
    μ_ρ(E) <= μ_ρ(R^{n+1}) < ∞, so μ_ρ(E) is a real number. *)
Lemma hsys_lower_mass_mu_fine (E : set NTZ) : mu E = (fine (mu E))%:E.
Proof.
have h0 := measure_nonnegative hmu E.
have h1 : (mu E < +oo)%E.
  exact: le_lt_trans (measure_mono hmu (subsetT E)) (hsys_mu_measure_finite hP).
by rewrite fineK // ge0_fin_numE.
Qed.

(** Source for [hsys_lower_mass_f_ge0]: Kolasiński (2026), proof of
    4.6: f(r) >= 0. *)
Lemma hsys_lower_mass_f_ge0 (r : R) : 0 <= f r.
Proof. exact: fine_ge0 (measure_nonnegative hmu _). Qed.

(** Source for [hsys_lower_mass_f_mono]: Kolasiński (2026), proof of
    4.6: f is non-decreasing. *)
Lemma hsys_lower_mass_f_mono (r1 r2 : R) : r1 <= r2 -> f r1 <= f r2.
Proof.
move=> hr; rewrite -lee_fin /hsys_lower_mass_f -!hsys_lower_mass_mu_fine.
by apply: (measure_mono hmu) => y /= hy; exact: lt_le_trans hy hr.
Qed.

(** Source for [hsys_lower_mass_annulus_open]: the set
    {y : t < |y - a| < s} is open in R^{n+1}. *)
Lemma hsys_lower_mass_annulus_open :
  open ([set y | t < NZ (y - a) < s] : set NTZ).
Proof.
have -> : ([set y | t < NZ (y - a) < s] : set NTZ) =
    [set y | mdist (a : NTZ) y < s] `&` ~` metric_closed_ball (a : NTZ) t.
  apply/seteqP; split=> y /=; rewrite /metric_closed_ball /=
    real_norm_metric_distanceE -opprB inner_normN.
    by case/andP => h1 h2; split=> //; apply/negP; rewrite -ltNge.
  by case=> h2 h1; apply/andP; split=> //; rewrite ltNge; apply/negP.
apply: openI; first exact: metric_open_ball_open.
exact/closed_openC/metric_closed_ball_closed.
Qed.

(** Source for [hsys_lower_mass_annulus]: Kolasiński (2026), proof of
    4.6: U(a, t) and {y : t < |y - a| < s} are disjoint subsets of
    U(a, s), so μ_ρ{y : t < |y - a| < s} <= f(s) - f(t). *)
Lemma hsys_lower_mass_annulus :
  fine (mu [set y : NTZ | t < NZ (y - a) < s]) <= f s - f t.
Proof.
have hU := hsys_lower_mass_mu_measurable (hsys_lower_mass_ball_borel a t).
have hd : forall y, [set y : NTZ | NZ (y - a) < t] y ->
    [set y : NTZ | t < NZ (y - a) < s] y -> False.
  by move=> y /= hy /andP[hy' _]; move: hy hy'; lra.
have hun := measure_disjoint_union hU hd.
have hsub : [set y : NTZ | NZ (y - a) < t] `|`
    [set y : NTZ | t < NZ (y - a) < s] `<=` [set y : NTZ | NZ (y - a) < s].
  by move=> y [hy|/andP[_ hy]] //=; exact: lt_trans hy hts.
have hle := measure_mono hmu hsub.
rewrite hun in hle.
rewrite lerBrDl -lee_fin EFinD /hsys_lower_mass_f.
by rewrite -!hsys_lower_mass_mu_fine.
Qed.

(** Source for [hsys_lower_mass_X_bound]: Kolasiński (2026), proof of
    4.6: by 2.8 (lem:K), ‖X(y)‖ = σ_1(X(y)) <= 1 for y ∈ M, hence
    |X(y)(w)| <= |w| (Federer 1.7.6, p. 33). *)
Lemma hsys_lower_mass_X_bound (y w : Z) : M y -> NZ (Xf y w) <= NZ w.
Proof.
move=> hy.
have h1 : (0 < 1 <= n.+1)%N by [].
have hk : (0 < n <= n.+1)%N by rewrite leqnSn andbT (leq_trans _ hn).
have [_ _ _ hsv _] := hsys_Psi_properties h1 hk (hXPsi hy).
rewrite (hsys_sv_one hZ hZ heZ h1) in hsv.
have hb := linear_operator_norm_bound hZ hZ heZ (hom_as_linear (Xf y)) w.
rewrite hom_as_linearE in hb.
apply: le_trans hb _.
exact: ler_piMl (inner_norm_nonnegative _ _) hsv.
Qed.

(** Source for [hsys_lower_mass_nu_bound]: Kolasiński (2026), proof of
    4.6: suppose g ∈ K(R^{n+1}, R^{n+1}) and |g(y)| <= 1 for
    y ∈ R^{n+1}. Then |g • X(grad φ)| <= |grad φ| on M and |φ g| <= φ;
    with (lower-mass:grad), 3.10(structure), 3.4(stress:bounds),
    0 <= φ <= 1 and spt φ ⊆ U(a, s),
    ν(g) <= 2 (s - t)^{-1} ∫_{M ∩ {y : t < |y - a| < s}} θ dH^n
            + h n^{-n/2} ∫ φ dμ_ρ
         <= 2 (s - t)^{-1} (f(s) - f(t)) + h n^{-n/2} f(s). *)
Lemma hsys_lower_mass_nu_bound (g : Z -> Z) : KV g ->
  (forall y, NZ (g y) <= 1) ->
  nu g <= 2 / (s - t) * (f s - f t) + h * (sqn ^+ n)^-1 * f s.
Proof.
move=> hg hg1.
have hMm := measure_restrict_is_measure hHm M.
have hst : 0 < s - t by rewrite subr_gt0.
have hc : 0 <= 2 / (s - t) by rewrite divr_ge0 // ltW.
pose E : set NTZ := [set y | t < NZ (y - a) < s].
have hEb : borel_set E := open_borel_set hsys_lower_mass_annulus_open.
have hER0 : E `<=` [set y | R0 < NZ y].
  by move=> y /andP[_ hy]; exact: (haway hy).2.
have hEm := hsys_lower_mass_HN_borel hEb.
have hiE := hmuE hEb hER0.
rewrite hsys_lower_mass_mu_fine in hiE.
pose thE := fun y => if y \in (E : set TZ) then theta y else 0.
have hon (y : TZ) : (E : set TZ) y -> thE y = theta y.
  by move=> hy; rewrite /thE mem_set.
have hoff (y : TZ) : ~ (E : set TZ) y -> thE y = 0.
  by move=> hy; rewrite /thE memNset.
have hiE' := (hsys_restrict_integral_iff M _ hHm hEm hon hoff).1 hiE.
have hiEc := real_total_integral_scale hMm (2 / (s - t)) hiE'.
have hI := hsys_lower_mass_nu_integral hSigma haway hphi1 hgrad hspt hsptc hg.
have hle : forall y, M y ->
    theta y * dotZ (g y) (Xf y (gphi y)) <= 2 / (s - t) * thE y.
  move=> y hy.
  have hth : 0 <= theta y.
    exact: le_trans (exprn_ge0 _ (sqrtr_ge0 _)) (htheta hy).
  have [hyE|hyE] := pselect (E y); last first.
    rewrite (hg0 hyE) linear0 (bil0r (inner_bilinear hZ)) mulr0.
    by rewrite (hoff _ hyE) mulr0.
  rewrite (hon _ hyE) mulrC; apply: ler_wpM2r => //.
  apply: le_trans (ler_norm _) _; apply: le_trans (inner_cauchy hZ _ _) _.
  apply: le_trans (ler_wpM2r (inner_norm_nonnegative _ _) (hg1 y)) _.
  rewrite mul1r; apply: le_trans (hsys_lower_mass_X_bound _ hy) _.
  exact: hgbd.
have hI1 := measure_integral_monotone hMm hI hiEc (hsys_restrict_le hHm hle).
rewrite lee_fin in hI1.
have [_ [b [hb htau]]] := hsys_3_4_2_tau hP hn hH
  (hsys_lower_mass_phi_KV hphi1 hsptc hg).
have hphiK := hsys_lower_mass_phi_K hphi1 hsptc.
have hp := hsys_3_4_integral hP hphiK.
have hbp : b <= hsys_mu_value u Du rho phi.
  rewrite -lee_fin; apply: (measure_integral_monotone hmu hb hp).
  apply: (real_total_pointwise_order_almost hmu) => y.
  rewrite inner_normZ; have /andP[h0 _] := hphi01 y.
  by rewrite ger0_norm //; apply: ler_piMr => //.
have hpf : hsys_mu_value u Du rho phi <= f s.
  have hS := hsys_lower_mass_mu_measurable (hsys_lower_mass_ball_borel a s).
  have hoffS : forall y, ~ [set y : NTZ | NZ (y - a) < s] y -> phi y = 0.
    move=> y hy; apply: contrapT => hne; apply: hy; apply: hspt.
    exact: subset_closure.
  have := real_total_integral_supported_upper_bound hmu hS ltr01 hp
    (fun y _ => (andP (hphi01 y)).2) hoffS.
  by rewrite mul1e hsys_lower_mass_mu_fine lee_fin.
have hhn : 0 <= h * (sqn ^+ n)^-1.
  by rewrite mulr_ge0 // invr_ge0 exprn_ge0 // sqrtr_ge0.
have htau' : - hsys_tau_value H u Du rho (fun y => phi y *: g y) <=
    h * (sqn ^+ n)^-1 * f s.
  apply: le_trans (ler_norm _) _; rewrite normrN.
  apply: le_trans htau _; apply: ler_wpM2l => //.
  exact: le_trans hbp hpf.
rewrite /hsys_lower_mass_nu (hsys_upper_integral_value hI).
apply: lerD htau'; apply: le_trans hI1 _.
apply: ler_wpM2l => //; exact: hsys_lower_mass_annulus.
Qed.

(** Source for [hsys_lower_mass_step]: Kolasiński (2026), proof of 4.6,
    lines 1083–1100: by 3.10(structure),
    ∫_{M ∩ U(a,s)} θ dH^n = f(s) < ∞; since θ >= n^{n/2} on M,
    H^n(M ∩ U(a, s)) <= n^{-n/2} f(s); since φ(y) = 1 for |y - a| <= t,
    ∫_{M ∩ U(a,s)} φ θ dH^n >= ∫_{M ∩ U(a,t)} θ dH^n = f(t). Then 4.1
    with m = n, d = n + 1, Ψ = Ψ_κ, the Borel set M ∩ U(a, s), the
    function ϑ = φ θ | M ∩ U(a, s), the map X | M ∩ U(a, s) and the
    linear functionals ζ and ν, with (lower-mass:rep), ζ(Dg) = -ν(g)
    and [hsys_lower_mass_nu_bound], gives
    f(t) <= Γ_κ n^{-1/2} f(s)^{1/n}
              (2 (s - t)^{-1} (f(s) - f(t)) + h n^{-n/2} f(s)).
    The restrictions to M ∩ U(a, s) are the restriction of H^n to
    U(a, s) ∩ M; f(s)^{1/n} is [real_power] (Federer 2.4.12). *)
Lemma hsys_lower_mass_step :
  f t <= hsys_Gamma n kappa * (sqn^-1 * real_power (f s) n%:R^-1) *
    (2 / (s - t) * (f s - f t) + h * (sqn ^+ n)^-1 * f s).
Proof.
have hMm := measure_restrict_is_measure hHm M.
have hn0 : (0 < n)%N by apply: leq_trans hn.
have hk : (0 < n <= n.+1)%N by rewrite hn0 leqnSn.
have hsq0 : 0 < sqn by rewrite sqrtr_gt0 ltr0n.
have hsqn0 : 0 < sqn ^+ n := exprn_gt0 _ hsq0.
have hth (y : Z) : M y -> 0 <= theta y.
  by move=> hy; exact: le_trans (ltW hsqn0) (htheta hy).
pose Us : set NTZ := [set y | NZ (y - a) < s].
pose M' : set TZ := (Us : set TZ) `&` M.
have hUsb := hsys_lower_mass_ball_borel a s.
have hUsR0 : Us `<=` [set y | R0 < NZ y] by move=> y hy; exact: (haway hy).2.
have hM'b : borel_set M' := hsys_borel_setI_TZ (hsys_borel_TZ hUsb) hMb.
have hM'm := measure_restrict_is_measure hHm M'.
have hM'mm : measure_measurable HN M'.
  exact: borel_regular_borel_measurable hHm
    (hausdorff_measure_borel_regular TZ n) _ hM'b.
have hM'fin : (HN M' < +oo)%E.
  exact: le_lt_trans (measure_mono hHm (@subIsetr _ _ _)) hMfin.
have hM'r : is_countably_measure_m_rectifiable HN n M'.
  exact: countably_measure_rectifiable_subset (@subIsetr _ _ _) hMr.
have his := hmuE hUsb hUsR0.
rewrite hsys_lower_mass_mu_fine in his.
have hthm' : is_measure_measurable_function (measure_restrict HN M')
    (real_total_integrand theta).
  rewrite /M' -hsys_restrict_restrict.
  exact: (@measurable_function_for_restricted_measure R _ _ _ hMm Us _ hthm).
have hphiT : continuous (phi : TZ -> real_line_metric R).
  move=> y; have h1 := @euclidean_distribution_inner_to_norm R n.+1 y.
  exact: continuous_comp h1 (hsys_lower_mass_phi_continuous hphi1 (x := y)).
have hphim : is_measure_measurable_function (measure_restrict HN M')
    (real_total_integrand phi).
  apply: (measurable_partial_real_embedding hM'm).
  exact: (dgpr_borel_restrict_measurable n M'
    (continuous_borel_function hphiT)).
have hvm := dgpr_real_total_multiply_measurable hM'm hphim hthm'.
have hvs : summable_real_functions (measure_restrict HN M')
    (fun y => phi y * theta y).
  apply: (hsys_restrict_dominated_summable (g := theta) hHm hvm).
    by exists (f s).
  move=> y [_ hy]; have /andP[h0 h1] := hphi01 y.
  by rewrite normrM !ger0_norm ?hth //; apply: ler_piMl => //; exact: hth.
have [A hA] := hvs.
have hzeta : forall (g : smooth_test_space (hsys_smooth_laws R n.+1))
    (Dg : Z -> Hom Z Z),
    (forall x, has_norm_differential NZ NZ setT
      (smooth_test_value _ g) x (Dg x)) ->
    is_measure_integral (measure_restrict HN M')
      (real_total_integrand (fun x => phi x * theta x * dotH (Dg x) (Xf x)))
      (- nu (smooth_test_value _ g))%:E.
  move=> g Dg hD.
  have [Dg0 [hC hD0]] := hsys_test_C1c g.
  have -> : Dg = Dg0.
    apply: funext => x.
    exact: (norm_differential_unique hNZ hNZ (hD x) (hD0 x)).
  rewrite -(hsys_lower_mass_divergence hP hn hv hSigma haway hphi1 hgrad hspt
    hsptc hC).
  exact: (hsys_lower_mass_rep hSigma haway hphi1 hspt hsptc
    (hsys_C1c_differential_compact_map hC)).
have [hne hcpt hconv hlam _] := hsys_Psi_dgpr_hypotheses hk hkappa.
have hsv1 : forall B, hsys_Psi kappa B ->
    dgpr_sv hZ hZ heZ (hsys_dim_one hk) B <= 1.
  by move=> B hB; have [_ _ _ hle _] := hsys_Psi_properties (hsys_dim_one hk)
    hk hB.
have hkap0 : 0 < kappa := lt_le_trans hsqn0 hkappa.
have hlam0 : 0 < (2 * kappa ^+ 2)^-1.
  by rewrite invr_gt0 mulr_gt0 // exprn_gt0.
have hv0 : forall x, M' x -> 0 <= phi x * theta x.
  move=> x [_ hx]; rewrite mulr_ge0 ?hth //.
  by case/andP: (hphi01 x).
have hXPsi' : forall x, M' x -> hsys_Psi kappa (Xf x).
  by move=> x [_ hx]; exact: hXPsi.
have hXm' : is_measure_measurable_function (measure_restrict HN M')
    (partial_function_total (fun y => (Xf y : HZZ))).
  rewrite /M' -hsys_restrict_restrict.
  exact: (@measurable_function_for_restricted_measure R _ _ _ hMm Us _ hXm).
have hnul := hsys_lower_mass_nu_linear hP hn hH hSigma haway hphi1 hgrad hspt
  hsptc.
have h41 := hsys_4_1_bound hne hcpt hconv hlam0 hlam hsv1 hM'b hM'fin hM'r
  hv0 hvs hXPsi' hXm' hnul hsys_lower_mass_nu_bound hzeta hA.
have hft : f t <= A.
  pose Ut : set NTZ := [set y | NZ (y - a) < t].
  have hUtb := hsys_lower_mass_ball_borel a t.
  have hUtR0 : Ut `<=` [set y | R0 < NZ y].
    by move=> y hy; exact: (haway (lt_trans hy hts)).2.
  have hit := hmuE hUtb hUtR0.
  rewrite hsys_lower_mass_mu_fine in hit.
  have eUt : (Ut : set TZ) `&` M = (Ut : set TZ) `&` M'.
    apply/seteqP; split=> y [hy hyM]; split=> //; last by case: hyM.
    by split=> //; exact: lt_trans hy hts.
  rewrite eUt in hit.
  pose tht := fun y => if y \in (Ut : set TZ) then theta y else 0.
  have hon (y : TZ) : (Ut : set TZ) y -> tht y = theta y.
    by move=> hy; rewrite /tht mem_set.
  have hoff (y : TZ) : ~ (Ut : set TZ) y -> tht y = 0.
    by move=> hy; rewrite /tht memNset.
  have hit' := (hsys_restrict_integral_iff M' _ hHm
    (hsys_lower_mass_HN_borel hUtb) hon hoff).1 hit.
  have hle : forall y, M' y -> tht y <= phi y * theta y.
    move=> y [_ hy].
    have [hyt|hyt] := pselect (Ut y).
      by rewrite (hon _ hyt) hphit ?mul1r // ltW.
    rewrite (hoff _ hyt) mulr_ge0 ?hth //.
    by case/andP: (hphi01 y).
  have := measure_integral_monotone hM'm hit' hA (hsys_restrict_le hHm hle).
  by rewrite lee_fin.
have hfinM' : HN M' = (fine (HN M'))%:E.
  by rewrite fineK // ge0_fin_numE // (measure_nonnegative hHm).
have hHM' : sqn ^+ n * fine (HN M') <= f s.
  pose thM := fun y => if y \in M' then theta y else 0.
  have hon (y : TZ) : M' y -> thM y = theta y.
    by move=> hy; rewrite /thM mem_set.
  have hoff (y : TZ) : ~ M' y -> thM y = 0.
    by move=> hy; rewrite /thM memNset.
  have his' : is_measure_integral (measure_restrict HN (M' `&` M'))
      (real_total_integrand theta) (f s)%:E by rewrite setIid.
  have his2 := (hsys_restrict_integral_iff M' _ hHm hM'mm hon hoff).1 his'.
  have hnn : function_nonnegative thM.
    move=> y; rewrite /thM; case: ifPn => // /set_mem [_ hy]; exact: hth.
  have hge : forall y, M' y -> sqn ^+ n <= thM y.
    by move=> y hy; rewrite hon //; exact: htheta hy.2.
  have hlow := real_total_integral_level_lower_bound hM'm
    (measure_restrict_measurable M' hM'mm) hsqn0 his2 hnn hge.
  by rewrite /measure_restrict setIid hfinM' -EFinM lee_fin in hlow.
have hfM0 : 0 <= fine (HN M') := fine_ge0 (measure_nonnegative hHm _).
have hfM : fine (HN M') <= (sqn ^+ n)^-1 * f s.
  have hi0 : 0 <= (sqn ^+ n)^-1 by rewrite invr_ge0 ltW.
  have := ler_wpM2l hi0 hHM'.
  by rewrite mulrA mulVf ?mul1r // gt_eqF.
have hrp : real_power (fine (HN M')) n%:R^-1 <=
    sqn^-1 * real_power (f s) n%:R^-1.
  apply: le_trans (real_power_monotone hfM0 hfM _) _.
    by rewrite invr_gt0 ltr0n.
  rewrite real_power_product ?invr_ge0 ?exprn_ge0 ?sqrtr_ge0
    ?hsys_lower_mass_f_ge0 //.
  rewrite -exprVn -real_power_natural_exponent ?invr_ge0 ?sqrtr_ge0 //.
  by rewrite real_power_root_cancel ?invr_ge0 ?sqrtr_ge0 ?ltr0n.
have hBv : 0 <= 2 / (s - t) * (f s - f t) + h * (sqn ^+ n)^-1 * f s.
  have hst : 0 < s - t by rewrite subr_gt0.
  rewrite addr_ge0 // mulr_ge0 ?hsys_lower_mass_f_ge0 //.
  - by rewrite divr_ge0 // ltW.
  - by rewrite subr_ge0 hsys_lower_mass_f_mono // ltW.
  - by rewrite mulr_ge0 // invr_ge0 ltW.
apply: le_trans hft _; apply: le_trans h41 _.
rewrite /hsys_Gamma; apply: (ler_wpM2r hBv).
have hG := ltW (hsys_Gamma_gt0 n kappa).
by apply: ler_wpM2l.
Qed.

End LowerMassStep.
