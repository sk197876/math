(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.6 (lem:sphere), second part: for L^1 almost all ρ ∈ J there is a
    continuous map v on ∂U(0, ρ) with u = v at H^{n-1} almost all points
    of ∂U(0, ρ), ∫_{∂U(0,ρ)} |Du|^n dH^{n-1} < ∞, and
    3.6(sphere): Σ_ρ(Dg) = τ_ρ(g) + β_ρ(g) for all
    g ∈ C^1_c(R^{n+1}, R^{n+1}) ([hsys_3_6_sphere]); and the consequence
    used in 4.7: every interval (ρ, 1) with 0 < ρ < 1 contains a regular
    radius ([hsys_regular_above]).

    The proof follows the last two paragraphs of the proof of 3.6. The
    family g_1, g_2, … of 2.2 is [hsys_C1c_separable]; the set T of the
    text is the intersection of the sets of radii given by
    3.6(sphere:ae) for each g_k ([hsys_3_6_sphere_ae]), by the
    continuity of ũ ([hsys_trace_continuous]), by u = ũ on spheres
    ([hsys_sphere_representative_ae]) and by the finiteness of
    ∫ |Du|^n on spheres ([hsys_sphere_power_summable]). For ρ ∈ T and
    v = ũ, the bounds |Σ_ρ(Dg)| <= μ_ρ(R^{n+1}) sup |Dg|,
    |τ_ρ(g)| <= h n^{-n/2} μ_ρ(R^{n+1}) sup |g| (3.4(2)) and
    |β_ρ(g)| <= sup |g| ∫_S |Du|^{n-1} dH^{n-1}, with the linearity of
    the three functionals, extend 3.6(sphere) from the g_k to all g. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From mathcomp Require Import lra.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP HilbertFormCompactness InnerMetric HomInner
  EuclideanHomInnerCharts Bilinear ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralBounds
  MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  SummableRealFunctionUP SummableRealArithmetic RadialHolderExtensionPolar
  BorelRegularMeasureUP BorelRegularRestriction TopologicalBorel
  BorelFunctionUP EuclideanLebesgueDimensions EuclideanBallVolume
  LebesgueScalarMeasure LebesgueIntervalCharacteristics HausdorffMeasure
  HausdorffClosedCoverAgreement EuclideanSphereMeasurable.
From Kolasinski2026 Require Import HsysNotation HsysNotationFacts
  HsysWeakSolution HsysCompactMaps HsysC1c HsysSeparable HsysPushSetting
  HsysPushMeasure HsysPushBounds HsysPushLinear HsysPushSummable
  HsysSphereValues
  HsysRegular HsysSphereTestStatement HsysSphereTest HsysSpherePolar
  HsysSphereIntegrand HsysSphereAe HsysSphereTrace HsysSphereRepresentative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [hsys_small_zero]: a real number x with |x| <= C ε for
    every ε > 0, where C > 0, is 0. *)
Lemma hsys_small_zero (R : realType) (x C : R) : 0 < C ->
  (forall e, 0 < e -> `|x| <= C * e) -> x = 0.
Proof.
move=> hC hx; apply/eqP; apply: contraT => hne.
have hpos : 0 < `|x| by rewrite normr_gt0.
have := hx (`|x| / (2 * C)) (divr_gt0 hpos (mulr_gt0 (ltr0Sn R 1) hC)).
have -> : C * (`|x| / (2 * C)) = `|x| / 2.
  by rewrite invfM mulrC -!mulrA mulVf ?gt_eqF // mulr1.
lra.
Qed.

Section SphereLinear.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation T := (inner_metric_space hX).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation hNZZ := (inner_norm_real_norm (hom_inner_productP hZ hZ heZ)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation KH := (@hsys_compact_maps R n.+1 _ _ hNZZ).
Local Notation KV := (@hsys_compact_maps R n.+1 _ _ hNZ).

Variables (u : X -> Z) (Du : X -> Hom X Z) (rho : R).
Hypothesis hP : hsys_push_hypotheses u Du rho.
Hypothesis hn2 : (2 <= n)%N.

(** Source for [hLm]: Federer 2.6.5, pp. 119–120: L^n is a measure. *)
Let hLm : is_measure Leb := euclidean_lebesgue_is_measure R n.
(** Source for [hlam]: Federer 2.1.2, p. 54: L^n ⌞ U(0, ρ) is a measure. *)
Let hlam : is_measure (measure_restrict Leb (hsys_ball 0 rho : set T)) :=
  measure_restrict_is_measure hLm _.

Variables (h : R) (H : Z -> R).
Hypothesis hH : hsys_coefficient h H.

(** Source for [hsys_tau_sub]: Kolasiński (2026), 3.3: τ_ρ is linear
    (the integrand is linear in g, Federer 1.7.1, p. 28, and the integral
    is additive, Federer 2.4.4(4), p. 82); the companion of
    [hsys_Sigma_value_sub]. *)
Lemma hsys_tau_sub (g1 g2 : Z -> Z) : KV g1 -> KV g2 ->
  hsys_tau_value H u Du rho (fun y => g1 y - g2 y) =
    hsys_tau_value H u Du rho g1 - hsys_tau_value H u Du rho g2.
Proof.
move=> h1 h2.
have [i1 _] := hsys_3_4_2_tau hP hn2 hH h1.
have [i2 _] := hsys_3_4_2_tau hP hn2 hH h2.
have hd := real_total_integral_subtract hlam i1 i2.
apply: hsys_upper_integral_value.
apply: (measure_integral_graph_equivalent _ hd) => x y.
rewrite !real_total_integrand_graph /=.
by rewrite (bilBr (inner_bilinear hZ)) mulrBr.
Qed.

End SphereLinear.

Section Sphere.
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
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation HM := (@hausdorff_measure R T (n - 1)).
Local Notation J := (@hsys_interval_J R).

Variables (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z).
Hypothesis hn2 : (2 <= n)%N.
Hypothesis hh : 0 <= h.
Hypothesis hW : hsys_weak_solution h H u Du.
Hypothesis hu : is_borel_function (u : T -> TZ).
Hypothesis hDu : is_borel_function (Du : T -> HXZ).

(** Source for [hn]: 0 < n, since 2 <= n (3.1). *)
Let hn : (0 < n)%N := ltnW hn2.
(** Source for [hL1m]: Federer 2.5.17, p. 111: L^1 is a measure. *)
Let hL1m : is_measure L1 := lebesgue_scalar_is_measure R.
(** Source for [hHm]: Federer 2.10.2(1), p. 171: H^{n-1} is a measure. *)
Let hHm : is_measure HM := hausdorff_measure_is_measure _ _.

(** Source for [hsys_sphere_extend]: Kolasiński (2026), proof of 3.6,
    last two paragraphs: if 0 < ρ < 1, ∫_S |Du|^n dH^{n-1} < ∞ for
    S = ∂U(0, ρ), u = ũ at H^{n-1} almost all points of S, and
    3.6(sphere) holds with v = u for g = g_k, k ∈ N, where every
    g ∈ C^1_c(R^{n+1}, R^{n+1}) is a limit of a subsequence of the g_k,
    then 3.6(sphere) holds with v = ũ for every
    g ∈ C^1_c(R^{n+1}, R^{n+1}). *)
Lemma hsys_sphere_extend (rho : R) (ut : X -> Z) (G : nat -> Z -> Z)
    (DG : nat -> Z -> Hom Z Z) :
  0 < rho -> rho < 1 ->
  (exists a : R, is_measure_integral (measure_restrict HM (hsys_sphere rho))
    (real_total_integrand (fun x => hsys_hom_norm (Du x) ^+ n)) a%:E) ->
  measure_almost_everywhere_on HM (hsys_sphere rho) [set x | u x = ut x] ->
  (forall i, hsys_C1c (G i) (DG i)) ->
  (forall g Dg, hsys_C1c g Dg ->
    exists s : nat -> nat, (forall i, (s i < s i.+1)%N) /\
      forall e, 0 < e -> exists i0, forall i, (i0 <= i)%N ->
        hsys_C1c_norm (fun y => G (s i) y - g y)
          (fun y => DG (s i) y - Dg y) < e) ->
  (forall k, hsys_Sigma_value u Du rho (DG k) =
    hsys_tau_value H u Du rho (G k) + hsys_beta_value Du u rho (G k)) ->
  forall g Dg, hsys_C1c g Dg ->
    hsys_Sigma_value u Du rho Dg =
      hsys_tau_value H u Du rho g + hsys_beta_value Du ut rho g.
Proof.
move=> hr0 hr1 [a ha] hrep hG hsep hk g Dg hg.
pose S := hsys_sphere (n := n) rho.
have hP := hsys_push_hypotheses_of_weak_solution hn hW hu hDu (ltW hr1).
have hS := measure_restrict_is_measure hHm S.
have hSr : is_borel_regular_measure (measure_restrict HM S).
  apply: (borel_regular_restrict_borel hHm
    (@hausdorff_measure_borel_regular R T (n - 1))).
  apply: closed_borel_set; rewrite /S /hsys_sphere.
  exact: euclidean_norm_sphere_closed.
have hmass : measure_restrict HM S setT =
    (rho ^+ (n - 1) * (n%:R * euclidean_unit_ball_volume R n))%:E.
  by rewrite /measure_restrict setIT; exact: hsys_sphere_hausdorff_finite.
have [B hB] := hsys_hom_norm_pred_holder hS hSr hn2 hDu hmass
  (ex_intro _ a ha).
have hB0 : 0 <= B.
  apply: (total_integral_nonnegative hS _ hB) => x.
  exact: exprn_ge0 (hsys_hom_norm_ge0 _).
(* β_ρ(g) with v = ũ is the integral of the integrand with v = u *)
have hbeta (g' : Z -> Z) (Dg' : Z -> Hom Z Z) : hsys_C1c g' Dg' ->
    exists d : R, is_measure_integral (measure_restrict HM S)
      (real_total_integrand (hsys_sphere_integrand Du u g')) d%:E /\
    `|d| <= hsys_C1c_norm g' Dg' * B /\
    hsys_beta_value Du u rho g' = d /\ hsys_beta_value Du ut rho g' = d.
  move=> hg'.
  have [d [hd hdb]] := hsys_sphere_integrand_summable hS hSr hn2 hDu hu
    (hsys_C1c_continuous hg') (hsys_C1c_sup_bound hg') hB.
  exists d; split=> //; split=> //; split.
    by rewrite hsys_beta_sphere_integral; exact: hsys_sphere_integral_value.
  rewrite hsys_beta_sphere_integral; apply: hsys_sphere_integral_value.
  apply: (measure_integral_almost_equal hS hd).
  apply: (measure_almost_everywhere_mono hS _ (hsys_almost_on_restrict hrep)).
  move=> x /= hx; exists (hsys_sphere_integrand Du u g' x)%:E.
  split; first exact/real_total_integrand_graph.
  by apply/real_total_integrand_graph; rewrite /hsys_sphere_integrand hx.
pose M := fine (hsys_mu_measure hP setT).
pose c : R := Num.sqrt (n%:R : R) ^+ n.
pose C := `|M| + `|h * c^-1 * M| + B + 1.
have hC : 0 < C by rewrite /C ltr_pwDr // !addr_ge0.
pose Xv (g' : Z -> Z) (Dg' : Z -> Hom Z Z) := hsys_Sigma_value u Du rho Dg' -
  hsys_tau_value H u Du rho g' - hsys_beta_value Du ut rho g'.
(* the bound |X(g')| <= C |g'| *)
have hbound (g' : Z -> Z) (Dg' : Z -> Hom Z Z) : hsys_C1c g' Dg' ->
    `|Xv g' Dg'| <= C * hsys_C1c_norm g' Dg'.
  move=> hg'.
  have hN0 : 0 <= hsys_C1c_norm g' Dg'.
    apply: le_trans (hsys_C1c_norm_ub hg' 0).
    by rewrite addr_ge0 // inner_norm_nonnegative.
  have hs := hsys_3_4_2_Sigma_sup hP hn2
    (hsys_C1c_differential_compact_map hg')
    (hsys_C1c_sup_differential_bound hg').
  have ht := hsys_3_4_2_tau_sup hP hn2 hW.1 (hsys_C1c_compact_map hg')
    (hsys_C1c_sup_bound hg').
  have [d [_ [hdb [_ hdut]]]] := hbeta g' Dg' hg'.
  rewrite /Xv hdut.
  apply: (le_trans (ler_normB _ _)); apply: (le_trans (lerD (ler_normB _ _)
    (lexx _))).
  apply: (le_trans (lerD (lerD hs ht) hdb)).
  rewrite /C !mulrDl mul1r -!addrA; apply: lerD.
    by rewrite (ler_wpM2r hN0 (ler_norm M)).
  apply: lerD.
    by rewrite mulrA (ler_wpM2r hN0 (ler_norm _)).
  by rewrite mulrC lerDl.
(* linearity of X *)
have hlin (g1 g2 : Z -> Z) (Dg1 Dg2 : Z -> Hom Z Z) :
    hsys_C1c g1 Dg1 -> hsys_C1c g2 Dg2 ->
    Xv (fun y => g1 y - g2 y) (fun y => Dg1 y - Dg2 y) =
      Xv g1 Dg1 - Xv g2 Dg2.
  move=> h1 h2.
  have h12 := hsys_C1c_sub h1 h2.
  have [d1 [i1 [_ [_ e1]]]] := hbeta _ _ h1.
  have [d2 [i2 [_ [_ e2]]]] := hbeta _ _ h2.
  have [d12 [i12 [_ [_ e12]]]] := hbeta _ _ h12.
  have hd := real_total_integral_subtract hS i1 i2.
  have hd' : is_measure_integral (measure_restrict HM S)
      (real_total_integrand (hsys_sphere_integrand Du u
        (fun y => g1 y - g2 y))) (d1 - d2)%:E.
    apply: (measure_integral_graph_equivalent _ hd) => x y.
    rewrite !real_total_integrand_graph /hsys_sphere_integrand /=.
    by rewrite (bilBl (inner_bilinear hZ)) mulrBr.
  have e3 : d12 = d1 - d2 by apply: EFin_inj; exact: measure_integral_unique
    i12 hd'.
  rewrite /Xv e1 e2 e12 e3.
  rewrite (hsys_Sigma_value_sub hP hn2 (hsys_C1c_differential_compact_map h1)
    (hsys_C1c_differential_compact_map h2)).
  rewrite (hsys_tau_sub hP hn2 hW.1 (hsys_C1c_compact_map h1)
    (hsys_C1c_compact_map h2)).
  lra.
(* X vanishes at the g_k *)
have hk0 k : Xv (G k) (DG k) = 0.
  have [d [_ [_ [eu eut]]]] := hbeta _ _ (hG k).
  rewrite /Xv eut (hk k) eu; lra.
suff hX0 : Xv g Dg = 0 by move: hX0; rewrite /Xv; lra.
apply: (hsys_small_zero hC) => e he.
have [s [_ hs]] := hsep g Dg hg.
have [i0 hi0] := hs e he.
pose k := s i0.
have hd := hsys_C1c_sub (hG k) hg.
have hl := hlin _ _ _ _ (hG k) hg.
rewrite hk0 sub0r in hl.
have hXg : Xv g Dg = - Xv (fun y => G k y - g y) (fun y => DG k y - Dg y).
  by rewrite hl opprK.
rewrite hXg normrN.
apply: (le_trans (hbound _ _ hd)).
exact: (ler_wpM2l (ltW hC) (ltW (hi0 i0 (leqnn i0)))).
Qed.

(** Source for [hsys_3_6_sphere]: Kolasiński (2026), 3.6 (lem:sphere),
    second part: under the standing hypotheses of 3.1, for L^1 almost
    all ρ ∈ J there is a map v which is continuous on ∂U(0, ρ), agrees
    with u at H^{n-1} almost all points of ∂U(0, ρ), satisfies
    ∫_{∂U(0,ρ)} |Du|^n dH^{n-1} < ∞, and 3.6(sphere)
    Σ_ρ(Dg) = τ_ρ(g) + β_ρ(g) for every g ∈ C^1_c(R^{n+1}, R^{n+1}). *)
Theorem hsys_3_6_sphere :
  measure_almost_everywhere_on L1 J
    [set rho | exists v, hsys_sphere_trace H u Du rho v].
Proof.
have [ut hut] := hsys_approximate_representative u.
have [G [DG [hG hsep]]] := hsys_C1c_separable R n.+1 n.+1.
have hk : measure_almost_everywhere L1 (\bigcap_(k in setT)
    [set t | J t -> hsys_Sigma_value u Du t (DG k) =
      hsys_tau_value H u Du t (G k) + hsys_beta_value Du u t (G k)]).
  apply: (measure_almost_everywhere_countable hL1m (countableP _)) => k _.
  apply/measure_almost_everywhere_on_implication.
  exact: (hsys_3_6_sphere_ae hn2 hh hW hu hDu (@hsys_3_6_testP R n)
    (@hsys_3_6_test_boundedP R n) (hG k)).
have hc := (measure_almost_everywhere_on_implication _ _ _).1
  (hsys_trace_continuous hn2 hW hut).
have hr := (measure_almost_everywhere_on_implication _ _ _).1
  (hsys_sphere_representative_ae hn2 hu hut).
have hp := (measure_almost_everywhere_on_implication _ _ _).1
  (hsys_sphere_power_summable hn2 hW hu hDu).
have hall := measure_almost_everywhere_and hL1m
  (measure_almost_everywhere_and hL1m hk hc)
  (measure_almost_everywhere_and hL1m hr hp).
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono hL1m _ hall).
move=> rho [[hkr hcr] [hrr hpr]] hJ.
have /andP[hr0 hr1] := hJ.
have [a ha] := hpr hJ.
exists ut; split.
- exact: hcr hJ.
- exact: hrr hJ.
- rewrite (measure_upper_integral_unique
    (measure_upper_integral_specification _ _) ha.2.1).
  exact: ltry.
- apply: (hsys_sphere_extend hr0 hr1 (ex_intro _ a ha) (hrr hJ) hG hsep).
  by move=> k; exact: hkr k Logic.I hJ.
Qed.

(** Source for [hsys_regular_above]: Kolasiński (2026), proof of 4.7,
    first sentence: "By 3.6 there is a regular ρ' with ρ < ρ' < 1": the
    interval {ρ' : ρ < ρ' < 1} has positive L^1 measure, so it is not
    contained in the L^1 null set of non-regular radii (Federer 2.5.17,
    p. 111). *)
Corollary hsys_regular_above (rho : R) : 0 < rho -> rho < 1 ->
  exists rho', rho < rho' /\ hsys_regular H u Du rho'.
Proof.
move=> hr0 hr1.
have hae := hsys_3_6_sphere.
apply: contrapT => hno.
have hsub : (`]rho, 1[ : set R) `<=` J `\` [set t | exists v,
    hsys_sphere_trace H u Du t v].
  move=> t; rewrite /= in_itv /= => /andP[ht0 ht1].
  have htJ : J t by apply/andP; split; [exact: lt_trans ht0|].
  split; first exact: htJ.
  move=> hv; apply: hno; exists t; split; first exact: ht0.
  by split; [exact: htJ | exact: hv].
have hnull := measure_null_subset hL1m hsub hae.
rewrite lebesgue_open_interval_length ?(ltW hr1) // in hnull.
have h1 : 1 - rho = 0 by exact: EFin_inj.
by move: hr1; rewrite -subr_gt0 h1 ltxx.
Qed.

End Sphere.
