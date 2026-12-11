(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.3 (def:push), the functionals

      Σ_ρ(F) = ∫_{U(0,ρ)} F(u(x)) • (|Du|^{n-2} Du ∘ Du^* )(x) dL^n x,
      τ_ρ(g) = ∫_{U(0,ρ)} H(u(x)) J u(x) • g(u(x)) dL^n x,

    for F ∈ K(R^{n+1}, Hom(R^{n+1}, R^{n+1})) and g ∈ K(R^{n+1}, R^{n+1}),
    and 3.4(2) (mr:push:measure):

      |Σ_ρ(F)| <= ∫ |F| dμ_ρ,   |τ_ρ(g)| <= h n^{-n/2} ∫ |g| dμ_ρ,

    from |A ∘ A^*| <= ‖A‖ |A| <= |A|^2 and 2.5(1), with the forms
    |Σ_ρ(F)| <= μ_ρ(R^{n+1}) sup |F| and
    |τ_ρ(g)| <= h n^{-n/2} μ_ρ(R^{n+1}) sup |g| used in 3.6 and 4.6.
    The integrands are Borel functions since u and Du are Borel maps
    (HsysMapContinuity.v). Sources: Federer 1.7.4, 1.7.9, 2.4.4,
    2.4.9, 2.5.14. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormMetricContinuity NormMetricJointScale RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP InnerProductLaws InnerNormInequalities HilbertFormCompactness
  InnerMetric HomInner HomCompositionDeterminant EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  TopologicalProductMaps ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialExtendedOrderLoci PartialAbsolutePartsGraph
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction MeasurableFunctionUP MeasureStepIntegralIdentification
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralBounds
  MeasureIntegralGraphEquivalence MeasureIntegralComparison
  MeasureAbsoluteSummability SummableRealFunctionUP SummableRealArithmetic
  FiniteMeasureBoundedNorm BorelRegularMeasureUP TopologicalBorel
  BorelFunctionUP BorelFunctionBasic BVCurveMeasurable
  CompactSupportFunctionUP FunctionLatticeUP ContinuousVectorFamily
  CompactContinuousVectorFields.
From DPGPR Require Import DgprMainMeasure.
From Kolasinski2026 Require Import HsysNotation HsysNotationFacts
  HsysHadamard HsysWeakSolution HsysCompactMaps HsysVariationMeasureUP
  HsysPushSetting HsysDaniellRadon HsysPushMeasure HsysMapContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PushBounds.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation dotZ := (@euclidean_inner_product R n.+1).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation NZZ := (hom_norm hZ hZ heZ).
Local Notation hNZZ := (inner_norm_real_norm (hom_inner_productP hZ hZ heZ)).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation NTZ := (real_norm_metric_space hNZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).
Local Notation HZZ := (real_norm_metric_space hNZZ).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation KZ := (@compactly_supported_continuous_functions R NTZ).
Local Notation KH := (@hsys_compact_maps R n.+1 _ _ hNZZ).
Local Notation KV := (@hsys_compact_maps R n.+1 _ _ hNZ).

(** Source for [hsys_Sigma_value]: Kolasiński (2026), 3.3,
    Σ_ρ(F) = ∫_{U(0,ρ)} F(u(x)) • (|Du|^{n-2} Du ∘ Du^* )(x) dL^n x, as
    the upper integral of Federer 2.4.2, p. 81; • is the inner product
    of Hom(R^{n+1}, R^{n+1}) of 2.1 (Federer 1.7.9). *)
Definition hsys_Sigma_value (u : X -> Z) (Du : X -> Hom X Z) (rho : R)
    (F : Z -> Hom Z Z) : R :=
  fine (measure_upper_integral (measure_restrict Leb (hsys_ball 0 rho))
    (real_total_integrand (fun x =>
      @euclidean_hom_inner_product R n.+1 n.+1 (F (u x))
        (hsys_hom_norm (Du x) ^+ (n - 2) *:
          hom_comp (Du x) (hsys_adjoint (Du x)))))).

(** Source for [hsys_tau_value]: Kolasiński (2026), 3.3,
    τ_ρ(g) = ∫_{U(0,ρ)} H(u(x)) J u(x) • g(u(x)) dL^n x, as the upper
    integral of Federer 2.4.2, p. 81. *)
Definition hsys_tau_value (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z)
    (rho : R) (g : Z -> Z) : R :=
  fine (measure_upper_integral (measure_restrict Leb (hsys_ball 0 rho))
    (real_total_integrand (fun x =>
      H (u x) * dotZ (hsys_map_J Du x) (g (u x))))).

Variables (u : X -> Z) (Du : X -> Hom X Z) (rho : R).
Hypothesis hP : hsys_push_hypotheses u Du rho.
Local Notation lam := (measure_restrict Leb (hsys_ball 0 rho)).
Local Notation mu := (hsys_mu_measure hP).

Let hLm : is_measure Leb := euclidean_lebesgue_is_measure R n.
Let hlam : is_measure lam := measure_restrict_is_measure hLm _.
Let hmu : is_measure mu := hsys_daniell_radon_is_measure (hsys_mu_daniell hP).

(** Source for [hsys_borel_measurable]: Federer 2.3.2 and 2.2.3: a Borel
    map on R^n is L^n ⌞ U(0, ρ) measurable. *)
Lemma hsys_borel_measurable (Y : topologicalType) (f : T -> Y) :
  is_borel_function f -> is_measure_measurable_function lam
    (partial_function_total f).
Proof.
exact: borel_map_measure_measurable hlam (hsys_lam_borel_regular n rho).
Qed.

(** Source for [hsys_compose_u_borel]: Kolasiński (2026), 3.4: f ∘ u is a
    Borel map for continuous f on R^{n+1}. *)
Lemma hsys_compose_u_borel (Y : topologicalType) (f : NTZ -> Y) :
  continuous f -> is_borel_function (fun x : T => f (u x)).
Proof.
move=> hf; apply: (borel_function_composition (hsys_push_u_borel hP)).
apply: continuous_borel_function => z.
exact: continuous_comp (@euclidean_distribution_inner_to_norm R n.+1 z) (hf z).
Qed.

(** Source for [hsys_push_bound]: Kolasiński (2026), 3.4: if s is
    L^n ⌞ U(0, ρ) measurable and |s(x)| <= c f(u(x)) |Du(x)|^n with
    f ∈ K(R^{n+1}), then s is summable (Federer 2.4.9) and its integral
    a satisfies |a| <= c μ_ρ(f) (2.4.4(5)). *)
Lemma hsys_push_bound (s : X -> R) (f : Z -> R) (c : R) : KZ f ->
  is_measure_measurable_function lam (real_total_integrand s) ->
  (forall x, `|s x| <= c * (f (u x) * hsys_hom_norm (Du x) ^+ n)) ->
  is_measure_integral lam (real_total_integrand s)
    (fine (measure_upper_integral lam (real_total_integrand s)))%:E /\
  `|fine (measure_upper_integral lam (real_total_integrand s))| <=
    c * hsys_mu_value u Du rho f.
Proof.
move=> hf hs hb.
have hi := hsys_mu_value_integral hP hf.
have hG := real_total_integral_scale hlam c hi.
have hG' := real_total_integral_scale hlam (- c) hi.
have hdom : measure_almost_everywhere lam (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand s))
    (real_total_integrand
      (fun x => c * (f (u x) * hsys_hom_norm (Du x) ^+ n)))).
  apply: (measure_almost_everywhere_mono hlam _
    (measure_almost_everywhere_true hlam)) => x _.
  exists (`|s x|)%:E, (c * (f (u x) * hsys_hom_norm (Du x) ^+ n))%:E; split.
    exists (s x)%:E; split => //; exact/real_total_integrand_graph.
  by split; [exact/real_total_integrand_graph | rewrite lee_fin hb].
have hGs : is_measure_summable lam (real_total_integrand
    (fun x => c * (f (u x) * hsys_hom_norm (Du x) ^+ n))).
  by exists (c * hsys_mu_value u Du rho f).
have [[a ha] _] := measure_dominated_summable hlam hs hGs hdom.
rewrite (hsys_upper_integral_value ha); split => //.
have hle (g1 g2 : X -> R) : (forall x, g1 x <= g2 x) ->
    measure_almost_everywhere lam (partial_extended_le_locus
      (real_total_integrand g1) (real_total_integrand g2)).
  move=> h12; apply: (measure_almost_everywhere_mono hlam _
    (measure_almost_everywhere_true hlam)) => x _.
  exists (g1 x)%:E, (g2 x)%:E.
  by split; [exact/real_total_integrand_graph |
    split; [exact/real_total_integrand_graph | rewrite lee_fin h12]].
rewrite ler_norml; apply/andP; split.
  rewrite -mulNr -lee_fin; apply: (measure_integral_monotone hlam hG' ha).
  apply: hle => x; rewrite mulNr lerNl; apply: le_trans _ (hb x).
  by rewrite -normrN; exact: ler_norm.
rewrite -lee_fin; apply: (measure_integral_monotone hlam ha hG).
by apply: hle => x; apply: le_trans (ler_norm _) (hb x).
Qed.

(** Source for [hsys_hom_norm_power_continuous]: A ↦ |A|^k is continuous
    on Hom(R^n, R^{n+1}). *)
Lemma hsys_hom_norm_power_continuous (k : nat) :
  continuous (fun A : HXZ => (hsys_hom_norm A ^+ k : real_line_metric R)).
Proof.
have hN : continuous (fun A : HXZ => (hsys_hom_norm A : real_line_metric R)).
  under eq_fun do rewrite hsys_hom_normE.
  exact: (@real_norm_metric_norm_continuous R _ _
    (inner_norm_real_norm (hom_inner_productP hX hZ heX))).
elim: k => [|k ih].
  by under eq_fun do rewrite expr0; exact: cst_continuous.
under eq_fun do rewrite exprSr.
by move=> A; exact: (@continuousM R HXZ _ _ A (ih A) (hN A)).
Qed.

Hypothesis hn2 : (2 <= n)%N.

(** Source for [hsys_Sigma_pointwise]: Kolasiński (2026), 3.4:
    |F • (|A|^{n-2} A ∘ A^* )| <= |F| |A|^{n-2} |A ∘ A^*| <= |F| |A|^n,
    by Cauchy's inequality and |A ∘ A^*| <= ‖A‖ |A| <= |A|^2. *)
Lemma hsys_Sigma_pointwise (G : Hom Z Z) (A : Hom X Z) :
  `|@euclidean_hom_inner_product R n.+1 n.+1 G
      (hsys_hom_norm A ^+ (n - 2) *: hom_comp A (hsys_adjoint A))| <=
    1 * (NZZ G * hsys_hom_norm A ^+ n).
Proof.
rewrite mul1r /euclidean_hom_inner_product.
rewrite (bilZr (inner_bilinear (hom_inner_productP hZ hZ heZ))) /=.
have ha : 0 <= hsys_hom_norm A ^+ (n - 2).
  by rewrite exprn_ge0 ?hsys_hom_norm_ge0.
rewrite normrM ger0_norm //.
have -> : hsys_hom_norm A ^+ n =
    hsys_hom_norm A ^+ (n - 2) * hsys_hom_norm A ^+ 2.
  by rewrite -exprD subnK.
rewrite mulrCA; apply: ler_wpM2l => //.
apply: le_trans (inner_cauchy (hom_inner_productP hZ hZ heZ) _ _) _.
apply: ler_wpM2l; first exact: inner_norm_nonnegative.
exact: hsys_AAstar_norm.
Qed.

(** Source for [hsys_Sigma_measurable]: Kolasiński (2026), 3.4: the
    integrand of Σ_ρ(F) is L^n ⌞ U(0, ρ) measurable, since u, Du are
    Borel maps and F, A ↦ |A|^{n-2} A ∘ A^* and • are continuous. *)
Lemma hsys_Sigma_measurable (F : Z -> Hom Z Z) : KH F ->
  is_measure_measurable_function lam (real_total_integrand (fun x =>
    @euclidean_hom_inner_product R n.+1 n.+1 (F (u x))
      (hsys_hom_norm (Du x) ^+ (n - 2) *:
        hom_comp (Du x) (hsys_adjoint (Du x))))).
Proof.
move=> hF.
have hFu : is_measure_measurable_function lam
    (partial_function_total (fun x => (F (u x) : HZZ))).
  exact: hsys_borel_measurable (hsys_compose_u_borel hF.1).
have hQ : continuous (fun A : HXZ => (hsys_hom_norm A ^+ (n - 2) *:
    hom_comp A (hsys_adjoint A) : HZZ)).
  have hp := topological_pair_continuous
    (hsys_hom_norm_power_continuous (k := (n - 2)%N))
    (@hsys_AAstar_continuous R n).
  move=> A; have hc := continuous_comp (hp A)
    (@real_norm_metric_joint_scale_continuous R _ _ hNZZ _).
  exact: hc.
have hQu : is_measure_measurable_function lam
    (partial_function_total (fun x => (hsys_hom_norm (Du x) ^+ (n - 2) *:
      hom_comp (Du x) (hsys_adjoint (Du x)) : HZZ))).
  apply: hsys_borel_measurable.
  exact: borel_function_composition (hsys_push_Du_borel hP)
    (continuous_borel_function hQ).
exact: (hsys_inner_pairing_measurable (hom_rank_one_baseP heZ heZ) hlam
  hFu hQu).
Qed.

(** Source for [hsys_3_4_2_Sigma]: Kolasiński (2026), 3.4(2), first
    inequality: for F ∈ K(R^{n+1}, Hom(R^{n+1}, R^{n+1})) the integrand of
    Σ_ρ(F) is summable, and |Σ_ρ(F)| <= ∫ |F| dμ_ρ. *)
Theorem hsys_3_4_2_Sigma (F : Z -> Hom Z Z) : KH F ->
  is_measure_integral lam (real_total_integrand (fun x =>
    @euclidean_hom_inner_product R n.+1 n.+1 (F (u x))
      (hsys_hom_norm (Du x) ^+ (n - 2) *:
        hom_comp (Du x) (hsys_adjoint (Du x)))))
    (hsys_Sigma_value u Du rho F)%:E /\
  exists b : R,
    is_measure_integral mu (real_total_integrand (fun y => NZZ (F y))) b%:E /\
    `|hsys_Sigma_value u Du rho F| <= b.
Proof.
move=> hF.
have hf : KZ (fun y => NZZ (F y)) := (hsys_compact_norm_positive hF).1.
have [hi hb] := hsys_push_bound hf (hsys_Sigma_measurable hF)
  (fun x => hsys_Sigma_pointwise (F (u x)) (Du x)).
split; first exact: hi.
exists (hsys_mu_value u Du rho (fun y => NZZ (F y))); split.
  exact: hsys_3_4_integral.
by rewrite -[X in _ <= X]mul1r.
Qed.

Variables (h : R) (H : Z -> R).
Hypothesis hH : hsys_coefficient h H.

(** Source for [hsys_tau_pointwise]: Kolasiński (2026), 3.4:
    |H(z) J(A) • w| <= h |J(A)| |w| <= h n^{-n/2} |w| |A|^n, by
    Cauchy's inequality and 2.5(1) ([hsys_hadamard_amgm_div]). *)
Lemma hsys_tau_pointwise (z w : Z) (A : Hom X Z) :
  `|H z * dotZ (hsys_J A) w| <=
    h * (Num.sqrt n%:R ^+ n)^-1 * (NZ w * hsys_hom_norm A ^+ n).
Proof.
have hn : (0 < n)%N by apply: leq_trans hn2.
have hh : 0 <= h := le_trans (normr_ge0 _) (hH.2 z).
rewrite normrM -mulrA; apply: ler_pM => //; first exact: hH.2.
apply: le_trans (inner_cauchy hZ _ _) _.
rewrite mulrCA mulrC; apply: ler_wpM2l; first exact: inner_norm_nonnegative.
exact: hsys_hadamard_amgm_div.
Qed.

(** Source for [hsys_tau_measurable]: Kolasiński (2026), 3.4: the
    integrand of τ_ρ(g) is L^n ⌞ U(0, ρ) measurable, since u, Du are
    Borel maps, H is a Borel function (2.4), and g, J and • are
    continuous ([hsys_J_continuous]). *)
Lemma hsys_tau_measurable (g : Z -> Z) : KV g ->
  is_measure_measurable_function lam (real_total_integrand (fun x =>
    H (u x) * dotZ (hsys_map_J Du x) (g (u x)))).
Proof.
move=> hg.
have hHu : is_measure_measurable_function lam
    (real_total_integrand (fun x => H (u x))).
  apply: (measurable_partial_real_embedding hlam).
  apply: hsys_borel_measurable.
  exact: borel_function_composition (hsys_push_u_borel hP) hH.1.
have hgu : is_measure_measurable_function lam
    (partial_function_total (fun x => (g (u x) : NTZ))).
  exact: hsys_borel_measurable (hsys_compose_u_borel hg.1).
have hJ : continuous (fun A : HXZ => (hsys_J A : NTZ)).
  move=> A; exact: continuous_comp (@hsys_J_continuous R n A)
    (@euclidean_distribution_inner_to_norm R n.+1 _).
have hJu : is_measure_measurable_function lam
    (partial_function_total (fun x => (hsys_map_J Du x : NTZ))).
  apply: hsys_borel_measurable.
  exact: borel_function_composition (hsys_push_Du_borel hP)
    (continuous_borel_function hJ).
have hp := hsys_inner_pairing_measurable heZ hlam hJu hgu.
have hm := @dgpr_real_total_multiply_measurable R T lam hlam
  (fun x => H (u x)) (fun x => dotZ (hsys_map_J Du x) (g (u x))) hHu hp.
exact: hm.
Qed.

(** Source for [hsys_3_4_2_tau]: Kolasiński (2026), 3.4(2), second
    inequality: for g ∈ K(R^{n+1}, R^{n+1}) the integrand of τ_ρ(g) is
    summable, and |τ_ρ(g)| <= h n^{-n/2} ∫ |g| dμ_ρ. *)
Theorem hsys_3_4_2_tau (g : Z -> Z) : KV g ->
  is_measure_integral lam (real_total_integrand (fun x =>
    H (u x) * dotZ (hsys_map_J Du x) (g (u x))))
    (hsys_tau_value H u Du rho g)%:E /\
  exists b : R,
    is_measure_integral mu (real_total_integrand (fun y => NZ (g y))) b%:E /\
    `|hsys_tau_value H u Du rho g| <= h * (Num.sqrt n%:R ^+ n)^-1 * b.
Proof.
move=> hg.
have hf : KZ (fun y => NZ (g y)) := (hsys_compact_norm_positive hg).1.
have [hi hb] := hsys_push_bound hf (hsys_tau_measurable hg)
  (fun x => hsys_tau_pointwise (u x) (g (u x)) (Du x)).
split; first exact: hi.
exists (hsys_mu_value u Du rho (fun y => NZ (g y))); split => //.
exact: hsys_3_4_integral.
Qed.

(** Source for [hsys_push_sup_bound]: Federer 2.4.4(5) and 2.4.3(2):
    if ∫ f dμ_ρ = b and 0 <= f <= c, then b <= c μ_ρ(R^{n+1}). *)
Lemma hsys_push_sup_bound (f : Z -> R) (b c : R) :
  is_measure_integral mu (real_total_integrand f) b%:E ->
  (forall y, f y <= c) -> b <= fine (mu setT) * c.
Proof.
move=> hb hc.
have hfin := hsys_mu_measure_finite hP.
have hT : mu setT = (fine (mu setT))%:E.
  by rewrite fineK // ge0_fin_numE ?hfin // measure_nonnegative.
have hci := finite_measure_constant_integral hmu c hT.
have hci' : is_measure_integral mu (real_total_integrand (fun _ => c))
    (c * fine (mu setT))%:E.
  apply: (measure_integral_graph_equivalent _ hci) => y z.
  by rewrite real_total_integrand_graph.
rewrite mulrC -lee_fin; apply: (measure_integral_monotone hmu hb hci').
apply: (measure_almost_everywhere_mono hmu _
  (measure_almost_everywhere_true hmu)) => y _.
exists (f y)%:E, c%:E.
by split; [exact/real_total_integrand_graph |
  split; [exact/real_total_integrand_graph | rewrite lee_fin hc]].
Qed.

(** Source for [hsys_3_4_2_Sigma_sup]: Kolasiński (2026), 3.4(2) in the
    form used in 3.6 and 4.6: |Σ_ρ(F)| <= μ_ρ(R^{n+1}) sup |F|, with c
    any upper bound of |F|. *)
Corollary hsys_3_4_2_Sigma_sup (F : Z -> Hom Z Z) (c : R) : KH F ->
  (forall y, NZZ (F y) <= c) ->
  `|hsys_Sigma_value u Du rho F| <= fine (mu setT) * c.
Proof.
move=> hF hc; have [_ [b [hb hle]]] := hsys_3_4_2_Sigma hF.
exact: le_trans hle (hsys_push_sup_bound hb hc).
Qed.

(** Source for [hsys_3_4_2_tau_sup]: Kolasiński (2026), 3.4(2) in the
    form used in 3.6 and 4.6: |τ_ρ(g)| <= h n^{-n/2} μ_ρ(R^{n+1}) sup |g|,
    with c any upper bound of |g|. *)
Corollary hsys_3_4_2_tau_sup (g : Z -> Z) (c : R) : KV g ->
  (forall y, NZ (g y) <= c) ->
  `|hsys_tau_value H u Du rho g| <=
    h * (Num.sqrt n%:R ^+ n)^-1 * (fine (mu setT) * c).
Proof.
move=> hg hc; have [_ [b [hb hle]]] := hsys_3_4_2_tau hg.
apply: le_trans hle _; apply: ler_wpM2l.
  rewrite mulr_ge0 // ?invr_ge0 ?exprn_ge0 ?sqrtr_ge0 //.
  exact: le_trans (normr_ge0 _) (hH.2 0).
exact: hsys_push_sup_bound hb hc.
Qed.

End PushBounds.
