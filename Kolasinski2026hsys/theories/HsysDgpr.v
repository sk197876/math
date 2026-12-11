(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    4.1 (mr:DGPR): the inequality of De Philippis, Gennaioli, Pigati and
    Rindler [DGPR26, Theorem 1.1] in the form used in section 4, for
    countably (H^m, m) rectifiable M (Option R, docs/divergences.md).

    Suppose 1 <= m <= d, Ψ ⊆ Hom(R^d, R^d) is non-empty, compact and
    convex, 0 < λ <= σ_m(X) and σ_1(X) <= Λ for X ∈ Ψ. Let
    Γ = [hsys_dgpr_constant d λ Λ]. Suppose M ⊆ R^d is a Borel set with
    H^m(M) < ∞ which is countably (H^m, m) rectifiable, ϑ : M -> [0, ∞)
    is H^m ⌞ M summable, X : M -> Ψ is H^m ⌞ M measurable, ν is a linear
    functional on K(R^d, R^d) with ν(g) <= B whenever |g| <= 1, and
    ζ(Dg) = −ν(g) for g ∈ D(R^d, R^d), where
    ζ(F) = ∫_M ϑ F • X dH^m. Then ∫_M ϑ dH^m <= Γ H^m(M)^{1/m} B.

    The manuscript takes λ = inf σ_m[Ψ] and Λ = sup σ_1[Ψ] and states the
    conclusion with ‖ν‖(R^d), which equals the least such B by 3.2(2);
    the version with ‖ν‖(R^d) is [hsys_4_1] in HsysDgprVariation.v. Here
    λ and Λ are bounds, which gives the manuscript's statement for the
    exact infimum and supremum and is the form used in 4.6
    (λ >= (2κ²)^{-1}, Λ <= 1).

    The proof is the application of DPGPR's
    [dgpr_theorem_1_1_rectifiable] (DPGPR2026/theories/DgprMainTheorem.v)
    with Y = R^d, K = Ψ, the bounds λ and Λ_HS = d^{1/2} Λ (DPGPR bounds the
    Hilbert–Schmidt norm |A|, and |A| <= d^{1/2} ‖A‖ = d^{1/2} σ_1(A) by
    Federer 1.7.9 and 2.1), the restriction Υ of ν to D(R^d, R^d), and
    the variation measure ‖Υ‖ of [dgpr_bounded_variation_measure], whose
    total mass is at most B. The space D(R^d, R^d) is the test space of
    Federer's realisation E(R^d, R^d) of 4.1.1 ([hsys_smooth_laws]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerProductUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates LinearBasis HomInner InnerConvex InnerMetric
  EuclideanHomInnerCharts OperatorNormUP OperatorNorm HomOperatorNorm
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionality
  PartialDensityProduct PartialExtendedOrderLoci PartialZeroExtension
  PartialZeroExtensionLaws
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureDensityUP MeasureDensity
  MeasureChangeOfDensity DensityCharacteristicIntegral MeasureSubsetIntegral
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP RadonMeasureUP FunctionLatticeUP
  CompactSupportFunctionUP DistributionVariationUP NormDifferentialUP
  NormClassOneUP NormRegularity NormOpenDomainLaws NormClassZeroTopology
  NormDifferentialDirectional
  SmoothFunctionSpaceUP SmoothFunctionSpaceSealed SmoothTestSpaces
  SmoothTestEvaluation HausdorffMeasure RectifiableSetUP TopologicalBorel
  BorelFunctionUP BorelFunctionBasic RealPower RealMetricBackground
  CompactContinuousVectorFields ExtendedRealOrderTopology.
From DPGPR Require Import DgprSingularValue DgprMainHypotheses DgprMainTheorem
  DgprMainVariation DgprMainMeasure DgprVarifoldWeight DgprMainCutoff
  DgprMichaelSimon DgprCompactCase DgprUpperEntropy.
From Kolasinski2026 Require Import HsysNotationFacts HsysCompactMaps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [hsys_dim_one]: Kolasiński (2026), 4.1, 1 <= m <= d
    implies 1 <= d, so that σ_1 is defined on Hom(R^d, R^d). *)
Lemma hsys_dim_one (m d : nat) : (0 < m <= d)%N -> (0 < 1 <= d)%N.
Proof. by case/andP=> hm hmd; rewrite /= (leq_trans hm hmd). Qed.

Section DgprConstant.
Variable R : realType.

(** Source for [hsys_dgpr_constant]: Kolasiński (2026), 4.1, the
    constant Γ, depending only on d, λ and Λ: DPGPR's constant of
    [dgpr_theorem_1_1_rectifiable] for the bounds λ and d^{1/2} Λ of the
    singular value σ_m and the Hilbert–Schmidt norm,
    Γ = [dgpr_compact_case_constant] d
          ([dgpr_upper_entropy_constant] d λ (d^{1/2} Λ)). *)
Definition hsys_dgpr_constant (d : nat) (lam Lam : R) : R :=
  dgpr_compact_case_constant d
    (dgpr_upper_entropy_constant d lam (Num.sqrt d%:R * Lam)).

(** Source for [hsys_dgpr_constant_gt0]: Kolasiński (2026), 4.1,
    0 < Γ < ∞; DPGPR [dgpr_compact_case_constant_gt0]. *)
Lemma hsys_dgpr_constant_gt0 (d : nat) (lam Lam : R) :
  0 < hsys_dgpr_constant d lam Lam.
Proof. exact: dgpr_compact_case_constant_gt0. Qed.

End DgprConstant.

Section TestSpace.
Variable R : realType.
Variable d : nat.
Local Notation X := (R_n R d).
Local Notation N := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R d)).

(** Source for [hsys_smooth_laws]: the realisation E(R^d, R^d) of the
    space of maps of class ∞ of Federer 4.1.1, p. 343
    ([SmoothFunctionSpace], SmoothFunctionSpaceSealed.v); its test space
    [smooth_test_space] is D(R^d, R^d), Federer 4.1.1, p. 344, used in
    Kolasiński (2026), 4.1(2). *)
Definition hsys_smooth_laws :=
  @SmoothFunctionSpace.laws R X X N N hN hN setT
    (fun x _ => norm_full_domain_interior N x).

End TestSpace.

Section DgprInequality.
Variable R : realType.
Variables d m : nat.
Hypothesis hm : (0 < m <= d)%N.
Local Notation X := (R_n R d).
Local Notation BX := (@euclidean_inner_productP R d).
Local Notation N := (inner_norm BX).
Local Notation hN := (inner_norm_real_norm BX).
Local Notation heX := (@coordinate_basisP R d).
Local Notation RnM := (inner_metric_space BX).
Local Notation NT := (real_norm_metric_space hN).
Local Notation HK := (@hausdorff_measure R RnM m).
Local Notation BH := (hom_inner_productP BX BX heX).
Local Notation hNH := (inner_norm_real_norm BH).
Local Notation HT := (real_norm_metric_space hNH).
Local Notation NH := (hom_norm BX BX heX).
Local Notation dotH := (@euclidean_hom_inner_product R d d).
Local Notation hE := (hsys_smooth_laws R d).
Local Notation DT := (smooth_test_space hE).
Local Notation tv := (smooth_test_value hE).
Local Notation Q := (hsys_compact_maps hN).

(** Source for [hsys_test_compact]: Federer 4.1.1, p. 344: every
    g ∈ D(R^d, R^d) is continuous with compact support, so that
    D(R^d, R^d) ⊆ K(R^d, R^d) (Kolasiński (2026), 4.1(2) applies ν to
    such g). *)
Lemma hsys_test_compact (g : DT) : Q (tv g).
Proof.
have hK := dgpr_test_norm_compact g.
split; last exact: hK.1.2.
have [D0 hD0] := (norm_class_firstP hN hN setT (tv g)).1
  (smooth_test_value_smooth hE g 1%N).
have hz := norm_class_one_zero hD0.
move=> x.
exact: (@norm_class_zero_continuous_at R X X N N hN hN setT _ x hz
  (Logic.I : setT x)).
Qed.

Variable nu : (X -> X) -> R.
Hypothesis hnu : hsys_compact_linear hN nu.

(** Source for [hsys_test_restriction_linear]: Kolasiński (2026), 4.1:
    the restriction of the linear functional ν to D(R^d, R^d) is linear,
    since [smooth_test_value] is linear (Federer 4.1.1, p. 344). *)
Lemma hsys_test_restriction_linear : linear (fun g : DT => (nu (tv g) : R^o)).
Proof.
move=> c g h /=.
have e : tv (c *: g + h) = (fun x => c *: tv g x + tv h x).
  by rewrite (smooth_test_values_linear hE).
rewrite e (hsys_compact_linear_add hnu); last exact: hsys_test_compact.
  by rewrite (hsys_compact_linear_scale hnu) //; exact: hsys_test_compact.
exact: hsys_compact_maps_scale (hsys_test_compact g).
Qed.

(** Source for [hsys_test_restriction]: Kolasiński (2026), 4.1: the
    distribution Υ ∈ D'(R^d, R^d) given by Υ(g) = ν(g); it is the
    functional to which [dgpr_theorem_1_1_rectifiable] is applied. *)
Definition hsys_test_restriction : Hom DT R^o :=
  @HomMap _ _ _ (fun g : DT => (nu (tv g) : R^o))
    (introT (asboolP _) hsys_test_restriction_linear).

Variable B : R.
Hypothesis hB : forall g, Q g -> (forall y, N (g y) <= 1) -> nu g <= B.

(** Source for [hsys_test_restriction_bound]: Kolasiński (2026), 4.1(1)
    with the argument of 4.1: if g ∈ D(R^d, R^d) and |g| <= c, then
    ν(g) <= c B, since |c^{-1} g| <= 1 for c > 0, and g = 0 for c = 0.
    This is the hypothesis of [dgpr_bounded_variation_measure]. *)
Lemma hsys_test_restriction_bound (g : DT) (c : R) :
  (forall x, N (tv g x) <= c) -> hsys_test_restriction g <= c * B.
Proof.
move=> hc; rewrite /hsys_test_restriction /=.
have hc0 : 0 <= c := le_trans (inner_norm_nonnegative BX _) (hc 0).
have [c0|cpos] := eqVneq c 0.
  have e : tv g = (fun _ => 0).
    apply: funext => x; apply/eqP; rewrite -(inner_norm_eq0 BX).
    by rewrite eq_le inner_norm_nonnegative andbT -c0 hc.
  by rewrite e (hsys_compact_linear_zero hnu) c0 mul0r.
have hc0' : 0 < c by rewrite lt0r cpos hc0.
have e : tv g = (fun x => c *: (c^-1 *: tv g x)).
  by apply: funext => x; rewrite scalerA mulfV // scale1r.
rewrite e (hsys_compact_linear_scale hnu); last first.
  exact: hsys_compact_maps_scale (hsys_test_compact g).
rewrite ler_pM2l //; apply: hB; first exact: hsys_compact_maps_scale
  (hsys_test_compact g).
move=> y; rewrite inner_normZ ger0_norm ?invr_ge0 //.
by rewrite ler_pdivrMl // mulr1.
Qed.

End DgprInequality.

Section DgprTheorem.
Variable R : realType.
Variables d m : nat.
Hypothesis hm : (0 < m <= d)%N.
Local Notation X := (R_n R d).
Local Notation BX := (@euclidean_inner_productP R d).
Local Notation N := (inner_norm BX).
Local Notation hN := (inner_norm_real_norm BX).
Local Notation heX := (@coordinate_basisP R d).
Local Notation RnM := (inner_metric_space BX).
Local Notation HK := (@hausdorff_measure R RnM m).
Local Notation BH := (hom_inner_productP BX BX heX).
Local Notation hNH := (inner_norm_real_norm BH).
Local Notation HT := (real_norm_metric_space hNH).
Local Notation NH := (hom_norm BX BX heX).
Local Notation dotH := (@euclidean_hom_inner_product R d d).
Local Notation hE := (hsys_smooth_laws R d).
Local Notation DT := (smooth_test_space hE).
Local Notation tv := (smooth_test_value hE).
Local Notation Q := (hsys_compact_maps hN).

(** Source for [hsys_test_differential_measurable]: Federer 3.1.1,
    p. 210, and 2.3.2, p. 73: the differential Dg of g ∈ D(R^d, R^d)
    is continuous, hence H^m ⌞ M measurable; as in DPGPR
    [dgpr_test_differential_measurable]. *)
Lemma hsys_test_differential_measurable (M : set RnM) (g : DT)
    (Dg : X -> Hom X X) :
  (forall x, has_norm_differential N N setT (tv g) x (Dg x)) ->
  is_measure_measurable_function (measure_restrict HK M)
    (partial_function_total (fun x => (Dg x : HT))).
Proof.
move=> hD.
have [D0 hD0] := (norm_class_firstP hN hN setT (tv g)).1
  (smooth_test_value_smooth hE g 1%N).
have -> : Dg = D0.
  apply: funext => x.
  exact: (norm_differential_unique hN hN (hD x)
    (norm_class_one_differential hD0 (Logic.I : setT x))).
apply: dgpr_borel_restrict_measurable; apply: continuous_borel_function.
exact: (dgpr_differential_field_continuous (norm_class_one_continuity hD0)).
Qed.

(** Source for [hsys_4_1_bound]: Kolasiński (2026), 4.1, the inequality
    4.1(3) under the additional hypothesis that M is countably (H^m, m)
    rectifiable (Option R, docs/divergences.md), with ‖ν‖(R^d) replaced
    by an upper bound B of the supremum 4.1(1), and λ, Λ bounds for
    σ_m and σ_1 on Ψ. The hypothesis 4.1(2), ζ(Dg) = −ν(g) with
    ζ(F) = ∫_M ϑ F • X dH^m, is stated for every g ∈ D(R^d, R^d) and
    its differential Dg. The conclusion reads
    ∫_M ϑ dH^m <= Γ H^m(M)^{1/m} B with Γ = [hsys_dgpr_constant] d λ Λ.
    Proof: De Philippis, Gennaioli, Pigati and Rindler (2026),
    Theorem 1.1 for rectifiable data ([dgpr_theorem_1_1_rectifiable]),
    with Y = R^d, K = Ψ, λ, Λ_HS = d^{1/2} Λ (Federer 1.7.9,
    [hom_operator_norm_comparison], and σ_1 = ‖·‖, [hsys_sv_one]), and
    the measure of [dgpr_bounded_variation_measure] (Federer 4.1.5,
    2.5.14); the integrals against (H^m ⌞ M) ⌞ ϑ are converted by
    Federer 2.4.10 ([measure_density_integral_iff]). *)
Theorem hsys_4_1_bound (Psi : set HT) (lam Lam : R) (M : set RnM)
    (vartheta : X -> R) (Xf : X -> Hom X X) (nu : (X -> X) -> R) (B a : R) :
  (exists A, Psi A) -> compact Psi -> is_inner_convex Psi -> 0 < lam ->
  (forall A, Psi A -> lam <= dgpr_sv BX BX heX hm A) ->
  (forall A, Psi A -> dgpr_sv BX BX heX (hsys_dim_one hm) A <= Lam) ->
  borel_set M -> (HK M < +oo)%E -> is_countably_measure_m_rectifiable HK m M ->
  (forall x, M x -> 0 <= vartheta x) ->
  summable_real_functions (measure_restrict HK M) vartheta ->
  (forall x, M x -> Psi (Xf x)) ->
  is_measure_measurable_function (measure_restrict HK M)
    (partial_function_total (fun x => (Xf x : HT))) ->
  hsys_compact_linear hN nu ->
  (forall g, Q g -> (forall y, N (g y) <= 1) -> nu g <= B) ->
  (forall (g : DT) (Dg : X -> Hom X X),
    (forall x, has_norm_differential N N setT (tv g) x (Dg x)) ->
    is_measure_integral (measure_restrict HK M)
      (real_total_integrand (fun x => vartheta x * dotH (Dg x) (Xf x)))
      (- nu (tv g))%:E) ->
  is_measure_integral (measure_restrict HK M) (real_total_integrand vartheta)
    a%:E ->
  a <= hsys_dgpr_constant d lam Lam * real_power (fine (HK M)) m%:R^-1 * B.
Proof.
move=> hne hK hconv hlam hsv hsv1 hMb hMf hMr htheta hsum hXv hXm hnu hB hz ha.
have hHm : is_measure HK := hausdorff_measure_is_measure RnM m.
have hHMm : is_measure (measure_restrict HK M) :=
  measure_restrict_is_measure hHm M.
have hop A : Psi A -> linear_operator_norm BX BX heX (hom_as_linear A) <= Lam.
  move=> hA; rewrite -(hsys_sv_one BX BX heX (hsys_dim_one hm) A);
  exact: hsv1.
have hNH A : Psi A -> NH A <= Num.sqrt d%:R * Lam.
  move=> hA; apply: le_trans (hom_operator_norm_comparison BX BX heX A).2 _.
  by apply: ler_wpM2l; [exact: sqrtr_ge0 | exact: hop].
have hLam : 0 < Lam.
  have [A hA] := hne.
  apply: lt_le_trans hlam _; apply: le_trans (hsv A hA) _.
  by apply: le_trans (dgpr_sv_le_operator_norm _ _ _ _ A) _; exact: hop.
have hd0 : (0 < d)%N by case/andP: hm => h1 h2; exact: leq_trans h1 h2.
have hLamHS : 0 < Num.sqrt d%:R * Lam by rewrite mulr_gt0 // sqrtr_gt0 ltr0n.
have [ups [hum hur hug hub]] := dgpr_bounded_variation_measure heX
  (hsys_test_restriction_bound hnu hB).
have [b hb] := hsum.
have hpos : measure_almost_everywhere (measure_restrict HK M)
    (partial_extended_nonnegative_locus (real_total_integrand vartheta)).
  apply: (measure_almost_everywhere_mono hHMm _ (dgpr_restrict_on m M)) => x hx.
  exists (vartheta x)%:E; split; first exact/real_total_integrand_graph.
  by rewrite lee_fin; exact: htheta.
have hH : @dgpr_main_hypotheses R d m hm X _ BX d (@coordinate_basis R d) _ _
    hE Psi lam (Num.sqrt d%:R * Lam) M vartheta Xf (hsys_test_restriction hnu)
    ups.
  constructor => //; last exact: le_lt_trans hub (ltry B).
  - exact: heX.
  - move=> g Dg hD.
    have hDm := hsys_test_differential_measurable M hD.
    have hFm := dgpr_hom_pairing_measurable heX hHMm hXm hDm.
    apply/(measure_density_integral_iff hHMm
      (measure_with_density_laws _ _) hb.1 hpos hFm).
    suff -> : partial_density_product
        (real_total_integrand (fun x => hom_inner BX BX heX (Xf x) (Dg x)))
        (real_total_integrand vartheta) =
      real_total_integrand (fun x => vartheta x * dotH (Dg x) (Xf x)).
      exact: hz g Dg hD.
    apply: partial_function_graph_extensionality => x z.
    rewrite partial_density_product_graph; split.
    + move=> [u [v [/real_total_integrand_graph hu
        [/real_total_integrand_graph hv <-]]]].
      apply/real_total_integrand_graph.
      by rewrite -hu -hv -EFinM mulrC (inner_symmetric BH).
    + move/real_total_integrand_graph => <-.
      exists (hom_inner BX BX heX (Xf x) (Dg x))%:E, (vartheta x)%:E.
      split; first exact/real_total_integrand_graph.
      split; first exact/real_total_integrand_graph.
      by rewrite -EFinM mulrC (inner_symmetric BH).
have hmain := @dgpr_theorem_1_1_rectifiable R d m hm lam
  (Num.sqrt d%:R * Lam) hlam hLamHS _ _ _ _ _ _ _ _ _ _ _ _ _ _ hH.
have hT : measure_measurable (measure_restrict HK M) setT.
  by apply: (dgpr_restrict_borel m M); apply: closed_borel_set; exact: closedT.
have hs := measurable_density_subset_integral hHMm
  (measure_with_density_laws _ _) hpos ha.1 hT.
have hext : partial_function_zero_extension (0 : extended_real_line R) setT
    (real_total_integrand vartheta) = real_total_integrand vartheta.
  apply: partial_function_graph_extensionality => x z.
  exact: partial_zero_extension_whole_graph.
rewrite /is_measure_subset_integral hext in hs.
have hmu := measure_integral_unique hs ha.
rewrite /dgpr_main_measure hmu in hmain.
have hC0 : 0 <= hsys_dgpr_constant d lam Lam * real_power (fine (HK M)) m%:R^-1.
  rewrite mulr_ge0 // ?real_power_nonnegative //.
  by rewrite ltW // hsys_dgpr_constant_gt0.
rewrite -lee_fin EFinM; apply: le_trans hmain _.
by apply: lee_wpmul2l; rewrite ?lee_fin.
Qed.

End DgprTheorem.
