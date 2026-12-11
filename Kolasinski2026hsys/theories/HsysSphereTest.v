(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.6 (lem:sphere), first part: the identity 3.6(1) (eq:sphere:test),

      ∫_J ϱ(s) (Σ_s(Dg) - τ_s(g)) dL^1 s
        = ∫_U ϱ(|x|) |Du(x)|^{n-2} g(u(x)) • Du(x)(|x|^{-1} x) dL^n x

    whenever ϱ ∈ D(J, R) and g ∈ C^1_c(R^{n+1}, R^{n+1}), and the
    boundedness of [J ∋ t ↦ Σ_t(Dg) - τ_t(g)] asserted in the second
    paragraph of the proof of 3.6. The statements are those of
    HsysSphereTestStatement.v.

    The proof follows the text: ω of HsysSphereOmega.v, the test map ψ
    of HsysSphereTestFunction.v, the identity of
    HsysSphereTestIdentity.v obtained from 2.4(1), and Fubini's theorem
    in HsysSphereFubini.v. The boundedness follows from 3.4(2):
    |Σ_t(Dg)| <= ∫ |Dg| dμ_t and |τ_t(g)| <= h n^{-n/2} ∫ |g| dμ_t, with
    ∫ f dμ_t = ∫_{U(0,t)} f(u(x)) |Du(x)|^n dL^n x
      <= sup |f| ∫_U |Du|^n dL^n
    for f ∈ K(R^{n+1})^+ (Federer 2.4.4(5), p. 82). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP HilbertFormCompactness InnerMetric HomInner
  EuclideanHomInnerCharts EuclideanLebesgueDimensions LebesgueScalarMeasure
  ExtendedRealOrderTopology PartialFunctionUP MeasureUP MeasureRestriction
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP
  SummableRealArithmetic BorelFunctionUP TopologicalBorel
  ContinuousMultilinearUP ContinuousMultilinearSealed NormRegularity
  CompactSupportFunctionUP.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysPushSetting HsysPushMeasure HsysPushBounds HsysPushSummable
  HsysVariationMeasureUP HsysC1c HsysSphereTestStatement HsysSphereOmega
  HsysSphereTestFunction HsysSphereTestIdentity HsysSphereFubini.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereTest.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation dotZ := (@euclidean_inner_product R n.+1).
Local Notation NX := (inner_norm hX).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation NZZ := (hom_norm hZ hZ heZ).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation NTZ := (real_norm_metric_space hNZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation J := (@hsys_interval_J R).
Local Notation alpha := (measure_restrict Leb (hsys_ball 0 1 : set T)).
Local Notation beta := (measure_restrict L1 J).
Local Notation KZ := (@compactly_supported_continuous_functions R NTZ).

Let hLeb : is_measure Leb := euclidean_lebesgue_is_measure R n.
Let ha : is_measure alpha := measure_restrict_is_measure hLeb _.
Let hb : is_measure beta :=
  measure_restrict_is_measure (lebesgue_scalar_is_measure R) _.

(** Source for [hsys_3_6_test]: Kolasiński (2026), 3.6(1)
    (eq:sphere:test), with the proof of 3.6 up to "This proves (1)":
    ω, ψ, the identity from 2.4(1), and Fubini's theorem (Federer 2.6.2)
    applied to the integrals of
    ω(|x|) Dg(u(x)) • (|Du|^{n-2} Du ∘ Du^* )(x) and of
    ω(|x|) H(u(x)) J u(x) • g(u(x)). *)
Theorem hsys_3_6_test (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z)
    (rho : R -> R) (a b : R) (g : Z -> Z) (Dg : Z -> Hom Z Z) :
  (2 <= n)%N -> 0 <= h -> hsys_weak_solution h H u Du ->
  is_borel_function (u : T -> TZ) -> is_borel_function (Du : T -> HXZ) ->
  norm_class_all_orders GS GS (fun _ => True) (rho : R^o -> R^o) ->
  0 < a -> a <= b -> b < 1 -> (forall s, ~ (a <= s <= b) -> rho s = 0) ->
  hsys_C1c g Dg ->
  exists A : R,
    is_measure_integral (measure_restrict L1 J)
      (real_total_integrand (fun s => rho s *
        (hsys_Sigma_value u Du s Dg - hsys_tau_value H u Du s g))) A%:E /\
    is_measure_integral (measure_restrict Leb (hsys_ball 0 1 : set T))
      (real_total_integrand (fun x => rho (NX x) *
        (hsys_hom_norm (Du x) ^+ (n - 2) *
          dotZ (g (u x)) (Du x ((NX x)^-1 *: x))))) A%:E.
Proof.
move=> hn2 _ hW hu hDu hrho ha0 hab hb1 hrho0 hg.
have hn0 : (0 < n)%N by apply: leq_trans hn2.
have hP r : r <= 1 -> hsys_push_hypotheses u Du r :=
  hsys_push_hypotheses_of_weak_solution hn0 hW hu hDu.
have [omega [hint hcl hder hz hc]] := hsys_sphere_omega hrho ha0 hab hb1
  hrho0.
have [M [_ hM]] := hsys_omega_bounded hab hder hz hc.
have hv s : s <= 0 \/ b <= s -> rho s = 0.
  case=> hs; apply: (hsys_rho_vanish hrho hrho0); last by right.
  by left; exact: le_trans hs (ltW ha0).
have hsec (x : X) : NX x < 1 -> is_measure_integral beta
    (real_total_integrand (fun s => if NX x < s then rho s else 0))
    (omega (NX x))%:E.
  move=> hx; apply: (hsys_omega_section hb1 hv hint).
  by rewrite inner_norm_nonnegative hx.
have hrhoS := hsys_rho_summable_J hb1 hv hint.
have hKH := hsys_C1c_differential_compact_map hg.
have hKV := hsys_C1c_compact_map hg.
have [hS1 _] := hsys_3_4_2_Sigma (hP 1 (lexx 1)) hn2 hKH.
have [hT1 _] := hsys_3_4_2_tau (hP 1 (lexx 1)) hn2 hW.1 hKV.
have [IS [hIS1 hIS2]] := hsys_sphere_fubini
  (F := hsys_Sigma_integrand Dg u Du)
  (Phi := fun s => hsys_Sigma_value u Du s Dg) hrhoS hsec
  (ex_intro _ (hsys_Sigma_value u Du 1 Dg) hS1)
  (fun s hs => (hsys_3_4_2_Sigma (hP s (ltW (andP hs).2)) hn2 hKH).1).
have [IT [hIT1 hIT2]] := hsys_sphere_fubini
  (F := hsys_tau_integrand g u Du H)
  (Phi := fun s => hsys_tau_value H u Du s g) hrhoS hsec
  (ex_intro _ (hsys_tau_value H u Du 1 g) hT1)
  (fun s hs => (hsys_3_4_2_tau (hP s (ltW (andP hs).2)) hn2 hW.1 hKV).1).
have [A0 [h1 h2]] := hsys_sphere_three_integrals hg hn2 hW ha0 hb1 hcl hder
  hz hc (ex_intro _ M hM).
have eA : A0 = IT by apply/EFin_inj; exact: measure_integral_unique h2 hIT2.
exists (IS - IT); split.
  have e : (fun s => rho s * (hsys_Sigma_value u Du s Dg -
      hsys_tau_value H u Du s g)) = (fun s => rho s *
      hsys_Sigma_value u Du s Dg - rho s * hsys_tau_value H u Du s g).
    by apply: funext => s; rewrite mulrBr.
  by rewrite e; have := real_total_integral_subtract hb hIS1 hIT1.
have e2 : (fun x => rho (NX x) * (hsys_hom_norm (Du x) ^+ (n - 2) *
    dotZ (g (u x)) (Du x ((NX x)^-1 *: x)))) =
    (fun x => omega (NX x) * hsys_Sigma_integrand Dg u Du x -
      (omega (NX x) * hsys_Sigma_integrand Dg u Du x -
        rho (NX x) * hsys_beta_integrand g u Du x)).
  by apply: funext => x; rewrite /hsys_beta_integrand; ring.
by rewrite e2 -eA; have := real_total_integral_subtract ha hIS2 h1.
Qed.

(** Source for [hsys_mu_sup_bound]: Kolasiński (2026), 3.3 and 3.4: for
    f ∈ K(R^{n+1}) with 0 <= f <= c and 0 < t <= 1,
    ∫ f dμ_t = ∫_{U(0,t)} f(u(x)) |Du(x)|^n dL^n x <= c m, where m is
    the integral of |Du|^n over U (Federer 2.4.4(5), p. 82, and 2.5.14,
    p. 107). *)
Lemma hsys_mu_sup_bound (u : X -> Z) (Du : X -> Hom X Z) (t : R)
    (hPt : hsys_push_hypotheses u Du t) (f : Z -> R) (c m e : R) :
  t <= 1 -> KZ f -> (forall y, 0 <= f y <= c) ->
  is_measure_integral alpha
    (real_total_integrand (fun x => hsys_hom_norm (Du x) ^+ n)) m%:E ->
  is_measure_integral (hsys_mu_measure hPt) (real_total_integrand f) e%:E ->
  e <= c * m.
Proof.
move=> ht1 hf hfc hm he.
have ee : e = hsys_mu_value u Du t f.
  by apply/EFin_inj; exact: measure_integral_unique he
    (hsys_3_4_integral hPt hf).
rewrite ee.
apply: (hsys_subball_le ht1 _ (hsys_mu_value_integral hPt hf)
  (real_total_integral_scale ha c hm)) => x.
have /andP[h0 h1] := hfc (u x).
have hp : 0 <= hsys_hom_norm (Du x) ^+ n.
  by rewrite exprn_ge0 ?hsys_hom_norm_ge0.
rewrite mulr_ge0 //=; exact: ler_wpM2r.
Qed.

(** Source for [hsys_3_6_test_bounded]: Kolasiński (2026), proof of 3.6,
    second paragraph: the function mapping t ∈ J onto
    Σ_t(Dg) - τ_t(g) is bounded. By 3.4(2), |Σ_t(Dg)| <= ∫ |Dg| dμ_t and
    |τ_t(g)| <= h n^{-n/2} ∫ |g| dμ_t, and both integrals are at most
    sup im(|g| + |Dg|) ∫_U |Du|^n dL^n by [hsys_mu_sup_bound]. *)
Theorem hsys_3_6_test_bounded (h : R) (H : Z -> R) (u : X -> Z)
    (Du : X -> Hom X Z) (g : Z -> Z) (Dg : Z -> Hom Z Z) :
  (2 <= n)%N -> 0 <= h -> hsys_weak_solution h H u Du ->
  is_borel_function (u : T -> TZ) -> is_borel_function (Du : T -> HXZ) ->
  hsys_C1c g Dg ->
  exists c : R, forall s, hsys_interval_J s ->
    `|hsys_Sigma_value u Du s Dg - hsys_tau_value H u Du s g| <= c.
Proof.
move=> hn2 hh0 hW hu hDu hg.
have hn0 : (0 < n)%N by apply: leq_trans hn2.
have hP r : r <= 1 -> hsys_push_hypotheses u Du r :=
  hsys_push_hypotheses_of_weak_solution hn0 hW hu hDu.
have [m hm] := hsys_push_summable (hP 1 (lexx 1)).
have hKH := hsys_C1c_differential_compact_map hg.
have hKV := hsys_C1c_compact_map hg.
pose c := hsys_C1c_norm g Dg.
have hk : 0 <= h * (Num.sqrt n%:R ^+ n)^-1.
  by rewrite mulr_ge0 // invr_ge0 exprn_ge0 // sqrtr_ge0.
exists (c * m + h * (Num.sqrt n%:R ^+ n)^-1 * (c * m)) => s hs.
have hs1 : s <= 1 := ltW (andP hs).2.
have [_ [bS [hbS hleS]]] := hsys_3_4_2_Sigma (hP s hs1) hn2 hKH.
have [_ [bT [hbT hleT]]] := hsys_3_4_2_tau (hP s hs1) hn2 hW.1 hKV.
have hfS : forall y, 0 <= NZZ (Dg y) <= c.
  move=> y; rewrite (hsys_compact_norm_positive hKH).2 /=.
  exact: (hsys_C1c_sup_differential_bound hg y).
have hfT : forall y, 0 <= NZ (g y) <= c.
  move=> y; rewrite (hsys_compact_norm_positive hKV).2 /=.
  exact: (hsys_C1c_sup_bound hg y).
apply: le_trans (ler_normB _ _) _; apply: lerD.
  apply: le_trans hleS _.
  exact: hsys_mu_sup_bound hs1 (hsys_compact_norm_positive hKH).1 hfS hm hbS.
apply: le_trans hleT _; apply: ler_wpM2l => //.
exact: hsys_mu_sup_bound hs1 (hsys_compact_norm_positive hKV).1 hfT hm hbT.
Qed.

(** Source for [hsys_3_6_testP]: [hsys_3_6_test] proves the statement
    [hsys_3_6_test_statement] of 3.6(1). *)
Corollary hsys_3_6_testP : hsys_3_6_test_statement R n.
Proof. exact: hsys_3_6_test. Qed.

(** Source for [hsys_3_6_test_boundedP]: [hsys_3_6_test_bounded] proves
    the statement [hsys_3_6_test_bounded_statement]. *)
Corollary hsys_3_6_test_boundedP : hsys_3_6_test_bounded_statement R n.
Proof. exact: hsys_3_6_test_bounded. Qed.

End SphereTest.
