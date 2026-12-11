(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    4.6 (lem:lower-mass), lines 990–1100 of the manuscript.

    Suppose 3.1, 0 <= R_0 < ∞, n^{n/2} <= κ < ∞, the distortion
    inequality of 3.10, ρ regular with K_ρ = v[∂U(0, ρ)] for v as in the
    second part of 3.6, a ∈ spt μ_ρ, 0 < r < ∞, dist(a, K_ρ) >= r and
    r <= |a| - R_0. Then
    μ_ρ U(a, r) >= (4 n^{1/2} Γ_κ)^{-n} min{r, h^{-1}}^n,
    where h^{-1} = ∞ if h = 0.

    The regular radius ρ is given through 0 < ρ < 1 and a map v with
    [hsys_sphere_trace] (the definition [hsys_regular]); dist(a, K_ρ) >= r
    is written as r <= |a - k| for k ∈ K_ρ. The proof follows the text:
    f(t) = μ_ρ U(a, t), (lower-mass:away), M, θ, X of 3.10, the cut-off φ
    ([hsys_4_6_cutoff]), the functionals ζ, ν and 4.1
    (HsysLowerMassFunctionals.v, HsysLowerMassBound.v), and 4.4 with
    c = 2 n^{-1/2} Γ_κ and b = h n^{-n/2} / 2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From mathcomp Require Import ring.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP InnerNormInequalities HilbertFormCompactness InnerMetric
  HomInner EuclideanHomInnerCharts EuclideanLebesgueDimensions
  NormDifferentialUP NormClassOneUP PartialFunctionUP MeasureUP MeasureBasic
  MeasureAlmostUP MeasureRestriction MeasurableFunctionUP MeasureIntegralUP
  SummableRealFunctionUP BorelRegularMeasureUP TopologicalBorel
  BorelFunctionUP HausdorffMeasure RectifiableSetUP MeasureSupport
  MeasureSupportLaws MetricClosedBalls ExtendedRealOrderTopology RealPower.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysDistortionSet HsysCompactMaps HsysPushSetting HsysDaniellRadon
  HsysPushMeasure HsysPushBounds HsysSphereValues HsysRegular HsysStructure
  HsysRadialCutoff HsysOde HsysLowerMassSetup HsysLowerMassFunctionals
  HsysLowerMassBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LowerMass.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation NTZ := (real_norm_metric_space hNZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation sqn := (Num.sqrt (n%:R : R)).

(** Source for [hsys_lower_mass_constants]: Kolasiński (2026), proof of
    4.6, last sentence: with c = 2 n^{-1/2} Γ_κ and b = h n^{-n/2} / 2,
    2 n c = 4 n^{1/2} Γ_κ, and, if h > 0, (2 b c)^{-1} >=
    (4 n^{1/2} Γ_κ)^{-1} h^{-1} (the text computes
    (2 b c)^{-1} = 2 n^{(n+2)/2} (4 n^{1/2} Γ_κ h)^{-1}). *)
Lemma hsys_lower_mass_constants (h G : R) : (0 < n)%N -> 0 < G ->
  2 * n%:R * (2 * sqn^-1 * G) = 4 * sqn * G /\
  (0 < h -> (4 * sqn * G)^-1 * h^-1 <=
    (2 * (h * (sqn ^+ n)^-1 / 2) * (2 * sqn^-1 * G))^-1).
Proof.
move=> hn hG.
have hs0 : 0 < sqn by rewrite sqrtr_gt0 ltr0n.
have hs1 : 1 <= sqn by rewrite -[X in X <= _]sqrtr1 ler_sqrt // ler1n.
have hsn : 1 <= sqn ^+ n by rewrite exprn_ege1.
split.
  have -> : 2 * n%:R * (2 * sqn^-1 * G) = 2 * sqn ^+ 2 * (2 * sqn^-1 * G).
    by rewrite sqr_sqrtr // ler0n.
  by field; rewrite gt_eqF.
move=> hh.
have e2bc : 2 * (h * (sqn ^+ n)^-1 / 2) * (2 * sqn^-1 * G) =
    2 * (sqn ^+ n * sqn)^-1 * G * h.
  by rewrite invfM; field; rewrite !gt_eqF // exprn_gt0.
have hq : 0 < (sqn ^+ n * sqn)^-1 by rewrite invr_gt0 mulr_gt0 // exprn_gt0.
rewrite e2bc -invfM lef_pV2 ?posrE ?mulr_gt0 //.
rewrite ler_pM2r // ler_pM2r //.
have hi : (sqn ^+ n * sqn)^-1 <= 1.
  by rewrite invr_le1 ?unitfE ?gt_eqF ?mulr_gt0 ?exprn_gt0 // mulr_ege1.
apply: le_trans (_ : 2 * (sqn ^+ n * sqn)^-1 <= 2 * 1) _.
  by rewrite ler_pM2l.
by rewrite mulr1; lra.
Qed.

(** Source for [hsys_4_6]: Kolasiński (2026), 4.6 (lem:lower-mass),
    lines 990–1100. Suppose 3.1 (0 <= h, u a weak solution with Borel
    representatives u and Du, 2 <= n, the hypotheses [hsys_push_hypotheses]
    which define μ_ρ), 0 <= R_0, n^{n/2} <= κ, |Du|^n <= κ |J u| at L^n
    almost all points of U ∩ {x : |u(x)| > R_0}, ρ regular with
    K_ρ = v[∂U(0, ρ)], a ∈ spt μ_ρ, 0 < r, dist(a, K_ρ) >= r (here
    r <= |a - k| for k ∈ K_ρ) and r <= |a| - R_0. Then
    μ_ρ U(a, r) >= (4 n^{1/2} Γ_κ)^{-n} min{r, h^{-1}}^n, where
    h^{-1} = ∞ if h = 0 ([hsys_min_inv]). *)
Theorem hsys_4_6 (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z)
    (R0 kappa rho : R) (hP : hsys_push_hypotheses u Du rho) (v : X -> Z)
    (a : Z) (r : R) :
  (2 <= n)%N -> 0 <= h -> hsys_weak_solution h H u Du ->
  is_borel_function (u : T -> TZ) -> is_borel_function (Du : T -> HXZ) ->
  0 <= R0 -> sqn ^+ n <= kappa ->
  measure_almost_everywhere_on Leb
    (hsys_ball 0 1 `&` [set x | R0 < NZ (u x)])
    [set x | hsys_hom_norm (Du x) ^+ n <= kappa * NZ (hsys_map_J Du x)] ->
  0 < rho < 1 -> hsys_sphere_trace H u Du rho v ->
  measure_support (hsys_mu_measure hP) a -> 0 < r ->
  (forall k, hsys_K v rho k -> r <= NZ (a - k)) -> r <= NZ a - R0 ->
  (((4 * sqn * hsys_Gamma n kappa)^-1 ^+ n * hsys_min_inv r h ^+ n)%:E <=
    hsys_mu_measure hP [set y : NTZ | (NZ (y - a) < r)%R])%E.
Proof.
move=> hn hh hW hu hDu hR0 hkappa hdist hrho hv ha hr haK haR.
have hn0 : (0 < n)%N by apply: leq_trans hn.
have hmu : is_measure (hsys_mu_measure hP) := hsys_daniell_radon_is_measure _.
pose f := hsys_lower_mass_f hP a.
have hball (t : R) : open ([set y | NZ (y - a) < t] : set NTZ).
  have -> : ([set y | NZ (y - a) < t] : set NTZ) =
      [set y | mdist (a : NTZ) y < t].
    apply/seteqP; split=> y /=; rewrite real_norm_metric_distanceE;
      by rewrite -opprB inner_normN.
  exact: metric_open_ball_open.
have hfpos (t : R) : 0 < t -> t <= r -> 0 < f t.
  move=> ht _.
  have hpos := (measure_support_positive_neighborhood hmu
    (measure_support_specification _) a).1 ha _ (hball t).
  have := hpos; rewrite /= subrr inner_norm0 => /(_ ht).
  by rewrite (hsys_lower_mass_mu_fine hP) lte_fin.
have haway (y : Z) : NZ (y - a) < r -> ~ hsys_K v rho y /\ R0 < NZ y.
  move=> hy; have eya : NZ (a - y) = NZ (y - a) by rewrite -opprB inner_normN.
  split; first by move=> hK; have := haK y hK; rewrite eya; lra.
  have := inner_norm_triangle hZ (a - y) y; rewrite subrK eya; lra.
have [M [theta [Xf [[hMb _ hMfin hMr] [[htheta hthm _ hXPsi hXm]
    [hmuE hSigma]]]]]] := hsys_3_10 hP hn hh hW hu hDu hR0 hkappa hdist hrho.
have hH := hW.1.
have hG := hsys_Gamma_gt0 n kappa.
pose c := 2 * sqn^-1 * hsys_Gamma n kappa.
pose b := h * (sqn ^+ n)^-1 / 2.
have hs0 : 0 < sqn by rewrite sqrtr_gt0 ltr0n.
have hc : 0 < c by rewrite /c !mulr_gt0 // invr_gt0.
have hb : 0 <= b.
  by rewrite /b divr_ge0 // mulr_ge0 // invr_ge0 exprn_ge0 // ltW.
have hmono (t s : R) : 0 < t -> t <= s -> s <= r -> f t <= f s.
  by move=> _ hts _; exact: hsys_lower_mass_f_mono.
have hode (t s : R) : 0 < t -> t < s -> s <= r ->
    f t <= c * real_power (f s) n%:R^-1 * (b * f s + (f s - f t) / (s - t)).
  move=> ht hts hsr.
  have [phi [Dphi [gphi [_ hphi1 hgrad hphi01 [hspt hsptc hphit hgbd hg0]]]]]
    := hsys_4_6_cutoff (d := n.+1) a ht hts.
  have haway' (y : Z) : NZ (y - a) < s -> ~ hsys_K v rho y /\ R0 < NZ y.
    by move=> hy; exact: haway (lt_le_trans hy hsr).
  have := hsys_lower_mass_step hn hH hh hkappa hv hMb hMfin hMr htheta hthm
    hXPsi hXm hmuE hSigma hts haway' hphi1 hgrad hphi01 hspt hsptc hphit hgbd
    hg0.
  move=> hle; apply: le_trans hle _; rewrite le_eqVlt; apply/orP; left.
  apply/eqP; have hst : s - t != 0 by rewrite subr_eq0 gt_eqF.
  rewrite /c /b /f; field.
  by rewrite hst !gt_eqF // exprn_gt0.
have [ec hbc] := hsys_lower_mass_constants h hn0 hG.
rewrite -/c -/b in ec hbc.
rewrite (hsys_lower_mass_mu_fine hP) lee_fin -/(hsys_lower_mass_f hP a r).
rewrite -exprMn.
have hK0 : 0 < (4 * sqn * hsys_Gamma n kappa)^-1.
  by rewrite invr_gt0 !mulr_gt0.
have [h0|hh0] := eqVneq h 0.
  have hb0 : b = 0 by rewrite /b h0 !mul0r.
  have := hsys_ode_b0 hn0 hc hb hfpos hmono hode hb0 hr (lexx r).
  by rewrite /hsys_min_inv h0 eqxx -/c ec.
have hhp : 0 < h by rewrite lt_def hh0 hh.
have hbp : 0 < b by rewrite /b divr_gt0 // mulr_gt0 // invr_gt0 exprn_gt0.
apply: le_trans (hsys_ode hn0 hc hb hfpos hmono hode hr (lexx r) hbp).
rewrite /hsys_min_inv (negbTE hh0) -/c ec.
have hmin0 : 0 <= Num.min r h^-1.
  by rewrite le_min ltW //= invr_ge0 ltW.
have h2bc : 0 <= (2 * b * c)^-1.
  by rewrite invr_ge0; apply: mulr_ge0 (ltW hc); apply: mulr_ge0.
apply: lerXn2r.
- by rewrite nnegrE mulr_ge0 // ltW.
- by rewrite nnegrE le_min h2bc mulr_ge0 // ltW.
rewrite le_min; apply/andP; split.
  by rewrite ler_pM2l // ge_min lexx.
apply: le_trans (hbc hhp); rewrite ler_pM2l //.
by rewrite ge_min lexx orbT.
Qed.

End LowerMass.
