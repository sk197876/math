(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 4.6 (lem:lower-mass), lines 1037–1063 of the manuscript: the
    linear functionals

      ζ(F) = Σ_ρ(φ F),
      ν(g) = ∫_M θ g • X(grad φ) dH^n - τ_ρ(φ g),

    for F ∈ K(R^{n+1}, Hom(R^{n+1}, R^{n+1})) and g ∈ K(R^{n+1}, R^{n+1}),
    the representation (lower-mass:rep) of ζ, and the identity
    ζ(Dg) = -ν(g) for g ∈ D(R^{n+1}, R^{n+1}) (here for every
    g ∈ C^1_c(R^{n+1}, R^{n+1})).

    The section fixes the objects of the proof: the standing hypotheses of
    3.1 in the form of [hsys_push_hypotheses], a map v as in the second
    part of 3.6 for the regular radius ρ (K_ρ = v[∂U(0, ρ)]), the set M,
    the functions θ, X of 3.10 with the conclusions of [hsys_3_10], a
    point a with (lower-mass:away) on U(a, s), and the cut-off φ with
    the properties of [hsys_4_6_cutoff]. The integral over M in ν(g) is
    the upper integral of Federer 2.4.2, p. 81, as for Σ_ρ and τ_ρ
    (HsysPushBounds.v); by 3.10 and 2.1(rank-one) its integrand is
    summable and it equals Σ_ρ(Dφ · g) ([hsys_lower_mass_nu_integral]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerProductUP InnerProductLaws
  InnerNormInequalities HilbertFormCompactness InnerMetric HomInner
  EuclideanHomInnerCharts NormDifferentialUP NormClassOneUP
  DifferentialGradientUP ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic MeasureUP MeasureBasic MeasureRestriction
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralBounds
  SummableRealFunctionUP
  SummableRealArithmetic TopologicalBorel BorelRegularMeasureUP
  HausdorffMeasure HausdorffClosedCoverAgreement RectifiableSetUP
  FunctionLatticeUP CompactSupportFunctionUP ContinuousVectorFamily
  CompactContinuousVectorFields VectorDaniellHypotheses MetricClosedBalls.
From DPGPR Require Import DgprHomNorms.
From Kolasinski2026 Require Import HsysNotation HsysNotationFacts
  HsysWeakSolution HsysCompactMaps HsysDistortionSet HsysPushSetting
  HsysPushMeasure HsysPushBounds HsysPushLinear HsysC1c HsysSphereValues
  HsysRegular HsysStructureIdentities HsysLowerMassSetup.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LowerMassFunctionals.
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

Variables (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z).
Variables (R0 kappa rho : R).
Hypothesis hP : hsys_push_hypotheses u Du rho.
Hypothesis hn : (2 <= n)%N.
Hypothesis hH : hsys_coefficient h H.
Variable v : X -> Z.
Hypothesis hv : hsys_sphere_trace H u Du rho v.
Local Notation mu := (hsys_mu_measure hP).

Variables (M : set TZ) (theta : Z -> R) (Xf : Z -> Hom Z Z).
Hypothesis htheta : forall y, M y -> Num.sqrt (n%:R : R) ^+ n <= theta y.
Hypothesis hXPsi : forall y, M y -> hsys_Psi kappa (Xf y).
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
Hypothesis haway : forall y, NZ (y - a) < s ->
  ~ hsys_K v rho y /\ R0 < NZ y.
Variables (phi : Z -> R) (Dphi : Z -> Hom Z R^o) (gphi : Z -> Z).
Hypothesis hphi1 : is_norm_class_one_field NZ NS setT phi Dphi.
Hypothesis hgrad : forall y, is_differential_gradient dotZ (Dphi y) (gphi y).
Hypothesis hspt : closure [set y : NTZ | phi y <> 0] `<=`
  [set y | NZ (y - a) < s].
Hypothesis hsptc : compact (closure [set y : NTZ | phi y <> 0]).

(** Source for [hsys_lower_mass_zeta]: Kolasiński (2026), proof of 4.6,
    ζ(F) = Σ_ρ(φ F) for F ∈ K(R^{n+1}, Hom(R^{n+1}, R^{n+1})). *)
Definition hsys_lower_mass_zeta (F : Z -> Hom Z Z) : R :=
  hsys_Sigma_value u Du rho (fun y => phi y *: F y).

(** Source for [hsys_lower_mass_nu]: Kolasiński (2026), proof of 4.6,
    ν(g) = ∫_M θ g • X(grad φ) dH^n - τ_ρ(φ g) for
    g ∈ K(R^{n+1}, R^{n+1}); the integral is the upper integral of
    Federer 2.4.2, p. 81, with respect to H^n ⌞ M. *)
Definition hsys_lower_mass_nu (g : Z -> Z) : R :=
  fine (measure_upper_integral (measure_restrict HN M)
    (real_total_integrand (fun y => theta y * dotZ (g y) (Xf y (gphi y))))) -
  hsys_tau_value H u Du rho (fun y => phi y *: g y).

(** Source for [hHm]: Federer 2.10.1, p. 171: H^n is a measure. *)
Let hHm : is_measure HN := hausdorff_measure_is_measure TZ n.

(** Source for [hsys_lower_mass_phi_continuous]: Federer 3.1.1, p. 210:
    φ is continuous. *)
Lemma hsys_lower_mass_phi_continuous :
  continuous (phi : NTZ -> real_line_metric R).
Proof. exact: hsys_class_one_scalar_continuous hphi1. Qed.

(** Source for [hsys_lower_mass_phi_K]: Federer 2.5.13, p. 106:
    φ ∈ K(R^{n+1}), since φ is continuous and spt φ is compact. *)
Lemma hsys_lower_mass_phi_K :
  compactly_supported_continuous_functions (phi : NTZ -> R).
Proof. by split; [exact: hsys_lower_mass_phi_continuous | exact: hsptc]. Qed.

(** Source for [hsys_lower_mass_phi_KH]: Kolasiński (2026), proof of 4.6:
    φ F ∈ K(R^{n+1}, Hom(R^{n+1}, R^{n+1})) for F in that space
    ([hsys_compact_maps_mul]). *)
Lemma hsys_lower_mass_phi_KH (F : Z -> Hom Z Z) : KH F ->
  KH (fun y => phi y *: F y).
Proof.
move=> hF; apply: hsys_compact_maps_mul => //.
- exact: hsys_lower_mass_phi_continuous.
- exact: hF.1.
Qed.

(** Source for [hsys_lower_mass_phi_KV]: Kolasiński (2026), proof of 4.6:
    φ g ∈ K(R^{n+1}, R^{n+1}) for g in that space. *)
Lemma hsys_lower_mass_phi_KV (g : Z -> Z) : KV g -> KV (fun y => phi y *: g y).
Proof.
move=> hg; apply: hsys_compact_maps_mul => //.
- exact: hsys_lower_mass_phi_continuous.
- exact: hg.1.
Qed.

(** Source for [hsys_lower_mass_spt_R0]: Kolasiński (2026), proof of
    4.6, (lower-mass:away): if spt G ⊆ spt φ ⊆ U(a, s), then
    spt G ∩ B(0, R_0) = ∅. *)
Lemma hsys_lower_mass_spt_R0 (W : lmodType R) (G : Z -> W) :
  closure [set y : NTZ | G y <> 0] `<=` closure [set y : NTZ | phi y <> 0] ->
  closure [set y : NTZ | G y <> 0] `&` [set y | NZ y <= R0] = set0.
Proof.
move=> hG; apply/seteqP; split=> // y [hy hyR].
have := (haway (hspt (hG y hy))).2; rewrite ltNge.
by rewrite hyR.
Qed.

(** Source for [hsys_lower_mass_spt_K]: Kolasiński (2026), proof of
    4.6, (lower-mass:away): if spt G ⊆ spt φ ⊆ U(a, s), then
    spt G ∩ K_ρ = ∅. *)
Lemma hsys_lower_mass_spt_K (W : lmodType R) (G : Z -> W) :
  closure [set y : NTZ | G y <> 0] `<=` closure [set y : NTZ | phi y <> 0] ->
  closure [set y : NTZ | G y <> 0] `&` hsys_K v rho = set0.
Proof.
move=> hG; apply/seteqP; split=> // y [hy hyK].
exact: (haway (hspt (hG y hy))).1 hyK.
Qed.

(** Source for [hsys_lower_mass_ball_borel]: Federer 2.8.1 and 2.2.1:
    the open ball U(a, r) of R^{n+1} is a Borel set. *)
Lemma hsys_lower_mass_ball_borel (r : R) :
  borel_set ([set y | NZ (y - a) < r] : set NTZ).
Proof.
apply: open_borel_set.
have -> : ([set y | NZ (y - a) < r] : set NTZ) =
    [set y | mdist (a : NTZ) y < r].
  apply/seteqP; split=> y /=; rewrite real_norm_metric_distanceE;
    by rewrite -opprB inner_normN.
exact: metric_open_ball_open.
Qed.

(** Source for [hsys_lower_mass_HN_borel]: Federer 2.10.1, p. 171, 2.1.3,
    p. 55, and 2.2.1: Borel subsets of R^{n+1} are H^n measurable, since
    H^n is Borel regular ([hausdorff_measure_borel_regular]); the norm
    topology and the inner product metric have the same Borel sets
    ([hsys_borel_TZ]). *)
Lemma hsys_lower_mass_HN_borel (E : set NTZ) : borel_set E ->
  measure_measurable HN (E : set TZ).
Proof.
move=> hE; apply: (borel_regular_borel_measurable hHm
  (hausdorff_measure_borel_regular TZ n)).
exact: hsys_borel_TZ.
Qed.

(** Source for [hsys_lower_mass_rep]: Kolasiński (2026), proof of 4.6,
    (lower-mass:rep): since spt φ ⊆ U(a, s), (lower-mass:away) and
    3.10(structure) give
    ζ(F) = ∫_{M ∩ U(a,s)} φ θ F • X dH^n for
    F ∈ K(R^{n+1}, Hom(R^{n+1}, R^{n+1})). The integral over
    M ∩ U(a, s) is the integral with respect to H^n ⌞ (U(a, s) ∩ M). *)
Lemma hsys_lower_mass_rep (F : Z -> Hom Z Z) : KH F ->
  is_measure_integral
    (measure_restrict HN (([set y | NZ (y - a) < s] : set TZ) `&` M))
    (real_total_integrand (fun y => phi y * theta y * dotH (F y) (Xf y)))
    (hsys_lower_mass_zeta F)%:E.
Proof.
move=> hF.
have hG := hsys_lower_mass_phi_KH hF.
have hS := hSigma hG
  (hsys_lower_mass_spt_R0 (hsys_mul_support (T := NTZ) (phi := phi) (w := F))).
have hB := hsys_lower_mass_HN_borel (hsys_lower_mass_ball_borel s).
have hon (y : TZ) : [set y : TZ | NZ (y - a) < s] y ->
    theta y * dotH (phi y *: F y) (Xf y) = phi y * theta y * dotH (F y) (Xf y).
  move=> _; rewrite /euclidean_hom_inner_product.
  by rewrite (bilZl (inner_bilinear (hom_inner_productP hZ hZ heZ))) /=
    mulrCA mulrA.
have hoff (y : TZ) : ~ [set y : TZ | NZ (y - a) < s] y ->
    theta y * dotH (phi y *: F y) (Xf y) = 0.
  move=> hy; have -> : phi y = 0.
    by apply: contrapT => hne; apply: hy; apply: hspt; exact: subset_closure.
  by rewrite scale0r /euclidean_hom_inner_product
    (bil0l (inner_bilinear (hom_inner_productP hZ hZ heZ))) mulr0.
exact: (proj2 (hsys_restrict_integral_iff M _ hHm hB hon hoff) hS).
Qed.

(** Source for [hsys_lower_mass_rank_one_zero]: Allard 2.3(4): 0 · b = 0. *)
Lemma hsys_lower_mass_rank_one_zero (b : Z) :
  dgpr_rank_one (0 : Hom Z R^o) b = 0.
Proof. by apply: hom_ext => w; rewrite dgpr_rank_oneE hom_zeroE scale0r. Qed.

(** Source for [hsys_lower_mass_rank_one_spt]: Federer 3.1.1, p. 209:
    Dφ(y) = 0 for y ∉ spt φ ([hsys_scalar_differential_zero]); hence
    spt(Dφ · g) ⊆ spt φ. *)
Lemma hsys_lower_mass_rank_one_spt (g : Z -> Z) :
  closure [set y : NTZ | dgpr_rank_one (Dphi y) (g y) <> 0] `<=`
    closure [set y : NTZ | phi y <> 0].
Proof.
apply: hsys_closure_min; first exact: closed_closure.
move=> y hy; apply: contrapT => hny; apply: hy.
by rewrite (hsys_scalar_differential_zero hphi1 hny)
  hsys_lower_mass_rank_one_zero.
Qed.

(** Source for [hsys_lower_mass_rank_one_KH]: Kolasiński (2026), proof of
    4.6: Dφ · g ∈ K(R^{n+1}, Hom(R^{n+1}, R^{n+1})) for
    g ∈ K(R^{n+1}, R^{n+1}): it is continuous ([hsys_rank_one_continuous])
    and spt(Dφ · g) ⊆ spt φ is compact. *)
Lemma hsys_lower_mass_rank_one_KH (g : Z -> Z) : KV g ->
  KH (fun y => dgpr_rank_one (Dphi y) (g y)).
Proof.
move=> hg; split.
  exact: hsys_rank_one_continuous (norm_class_one_continuity hphi1) hgrad
    hg.1.
rewrite (@compact_vector_norm_support_identity R NTZ _ _ hNZZ).
apply: (subclosed_compact _ hsptc); first exact: closed_closure.
exact: hsys_lower_mass_rank_one_spt.
Qed.

(** Source for [hsys_lower_mass_gradient_sym]: Federer 3.1.1, p. 209, and
    1.7.1, p. 28: Dφ(y)(w) = grad φ(y) • w. *)
Lemma hsys_lower_mass_gradient_sym (y w : Z) : Dphi y w = dotZ (gphi y) w.
Proof. by rewrite hgrad (inner_symmetric hZ). Qed.

(** Source for [hsys_lower_mass_nu_integral]: Kolasiński (2026), proof of
    4.6: for g ∈ K(R^{n+1}, R^{n+1}), 3.10(structure) applied to
    Dφ · g, whose support lies in spt φ ⊆ U(a, s), with (lower-mass:away)
    and 2.1(rank-one), (Dφ · g) • X = g • X(grad φ), gives
    ∫_M θ g • X(grad φ) dH^n = Σ_ρ(Dφ · g); in particular the
    integrand is H^n ⌞ M summable. *)
Lemma hsys_lower_mass_nu_integral (g : Z -> Z) : KV g ->
  is_measure_integral (measure_restrict HN M)
    (real_total_integrand (fun y => theta y * dotZ (g y) (Xf y (gphi y))))
    (hsys_Sigma_value u Du rho (fun y => dgpr_rank_one (Dphi y) (g y)))%:E.
Proof.
move=> hg.
have hS := hSigma (hsys_lower_mass_rank_one_KH hg)
  (hsys_lower_mass_spt_R0 (hsys_lower_mass_rank_one_spt (g := g))).
move: hS; congr is_measure_integral; congr real_total_integrand.
apply: funext => y.
by rewrite (hsys_rank_one_gradient _ _ (hsys_lower_mass_gradient_sym y)).
Qed.

(** Source for [hsys_lower_mass_nu_value]: Kolasiński (2026), proof of
    4.6: ν(g) = Σ_ρ(Dφ · g) - τ_ρ(φ g) for g ∈ K(R^{n+1}, R^{n+1})
    ([hsys_lower_mass_nu_integral]). *)
Lemma hsys_lower_mass_nu_value (g : Z -> Z) : KV g ->
  hsys_lower_mass_nu g =
    hsys_Sigma_value u Du rho (fun y => dgpr_rank_one (Dphi y) (g y)) -
    hsys_tau_value H u Du rho (fun y => phi y *: g y).
Proof.
by move=> hg; rewrite /hsys_lower_mass_nu
  (hsys_upper_integral_value (hsys_lower_mass_nu_integral hg)).
Qed.

(** Source for [hsys_lower_mass_nu_linear]: Kolasiński (2026), proof of
    4.6: ν is a linear functional on K(R^{n+1}, R^{n+1}): the integral
    over M is additive and homogeneous on summable functions (Federer
    2.4.4(3)(4), p. 82), its integrands being summable by
    [hsys_lower_mass_nu_integral], and τ_ρ is linear
    ([hsys_tau_value_add], [hsys_tau_value_scale]). *)
Lemma hsys_lower_mass_nu_linear : hsys_compact_linear hNZ hsys_lower_mass_nu.
Proof.
have hMm := measure_restrict_is_measure hHm M.
split.
  move=> g1 g2 hg1 hg2; rewrite /hsys_lower_mass_nu.
  have hi := real_total_integral_add hMm (hsys_lower_mass_nu_integral hg1)
    (hsys_lower_mass_nu_integral hg2).
  have hi' : is_measure_integral (measure_restrict HN M)
      (real_total_integrand (fun y =>
        theta y * dotZ (g1 y + g2 y) (Xf y (gphi y))))
      (hsys_Sigma_value u Du rho (fun y => dgpr_rank_one (Dphi y) (g1 y)) +
       hsys_Sigma_value u Du rho
         (fun y => dgpr_rank_one (Dphi y) (g2 y)))%:E.
    move: hi; congr is_measure_integral; congr real_total_integrand.
    by apply: funext => y; rewrite (bilDl (inner_bilinear hZ)) mulrDr.
  have e1 : (fun y => phi y *: (g1 y + g2 y)) =
      (fun y => phi y *: g1 y + phi y *: g2 y).
    by apply: funext => y; rewrite scalerDr.
  rewrite e1 (hsys_tau_value_add hP hn hH (hsys_lower_mass_phi_KV hg1)
    (hsys_lower_mass_phi_KV hg2)).
  rewrite (hsys_upper_integral_value hi').
  rewrite (hsys_upper_integral_value (hsys_lower_mass_nu_integral hg1)).
  rewrite (hsys_upper_integral_value (hsys_lower_mass_nu_integral hg2)).
  by rewrite opprD addrACA.
move=> c g hg; rewrite /hsys_lower_mass_nu.
have hi := real_total_integral_scale hMm c (hsys_lower_mass_nu_integral hg).
have hi' : is_measure_integral (measure_restrict HN M)
    (real_total_integrand (fun y =>
      theta y * dotZ (c *: g y) (Xf y (gphi y))))
    (c * hsys_Sigma_value u Du rho
       (fun y => dgpr_rank_one (Dphi y) (g y)))%:E.
  move: hi; congr is_measure_integral; congr real_total_integrand.
  by apply: funext => y; rewrite (bilZl (inner_bilinear hZ)) /= mulrCA.
have e1 : (fun y => phi y *: (c *: g y)) = (fun y => c *: (phi y *: g y)).
  by apply: funext => y; rewrite !scalerA mulrC.
rewrite e1 (hsys_tau_value_scale hP hn hH c (hsys_lower_mass_phi_KV hg)).
rewrite (hsys_upper_integral_value hi').
rewrite (hsys_upper_integral_value (hsys_lower_mass_nu_integral hg)).
by rewrite mulrBr.
Qed.

(** Source for [hsys_lower_mass_divergence]: Kolasiński (2026), proof of
    4.6: suppose g ∈ C^1_c(R^{n+1}, R^{n+1}) (in the text
    g ∈ D(R^{n+1}, R^{n+1})). Then φ g ∈ C^1_c(R^{n+1}, R^{n+1}),
    spt(φ g) ⊆ U(a, s) ⊆ R^{n+1} ∖ K_ρ, and D(φ g) = φ Dg + Dφ · g
    ([hsys_C1c_product]). From 3.8(regular), 2.1(rank-one),
    (lower-mass:away) and 3.10(structure),
    ζ(Dg) = Σ_ρ(D(φ g)) - Σ_ρ(Dφ · g)
          = τ_ρ(φ g) - ∫_M θ g • X(grad φ) dH^n = -ν(g). *)
Lemma hsys_lower_mass_divergence (g : Z -> Z) (Dg : Z -> Hom Z Z) :
  hsys_C1c g Dg -> hsys_lower_mass_zeta Dg = - hsys_lower_mass_nu g.
Proof.
move=> hg.
have hpg := hsys_C1c_product hphi1 hg.
have hreg := hsys_regular_identity hv hpg
  (hsys_lower_mass_spt_K (hsys_mul_support (T := NTZ) (phi := phi) (w := g))).
have hKg : KV g := hsys_C1c_compact_map hg.
have hKDg : KH Dg := hsys_C1c_differential_compact_map hg.
have hK1 := hsys_lower_mass_phi_KH hKDg.
have hK2 := hsys_lower_mass_rank_one_KH hKg.
have hadd := hsys_Sigma_value_add hP hn hK1 hK2.
rewrite /hsys_product_differential in hreg.
rewrite hadd in hreg.
rewrite hsys_lower_mass_nu_value // /hsys_lower_mass_zeta.
by rewrite -hreg opprB addrK.
Qed.

End LowerMassFunctionals.
