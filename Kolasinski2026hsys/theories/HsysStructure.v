(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.10 (lem:structure), with the addition of Option R (user decision of
    10 December 2026, PLAN.md): M is countably (H^n, n) rectifiable.

    The statement is shaped for [hsys_4_1] with m = n, d = n + 1 and
    Ψ = Ψ_κ: θ and X are total functions on R^{n+1}, of which only the
    values on M matter; θ is also H^n ⌞ M summable; the support condition
    spt F ∩ B(0, R_0) = ∅ is written with the closure of {F ≠ 0} in
    R^{n+1}. The proof assembles the steps of the text: the cut-off f of u
    (HsysStructureCutoff.v), the closed sets F_i of Hajłasz (2000),
    Theorem 12, the sets P and A (HsysStructureSets.v), (eq:structure:area)
    (HsysStructureArea.v), (eq:structure:A) (HsysStructureReduce.v), θ_0
    and M (HsysStructureDensity.v), the rectifiability of M
    (HsysStructureRectifiable.v), Υ and X (HsysStructureUpsilon.v) and the
    two identities (HsysStructureIdentities.v). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates LinearBasis InnerNorm InnerProductUP InnerMetric HomInner
  EuclideanHomInnerCharts HomCompositionDeterminant HilbertFormCompactness
  EuclideanLebesgueDimensions
  PartialFunctionUP PartialFunctionBasic MeasureUP MeasureBasic
  MeasureAlmostUP MeasureRestriction MeasurableFunctionUP MeasureIntegralUP
  SummableRealFunctionUP BorelRegularMeasureUP TopologicalBorel
  HausdorffMeasure RectifiableSetUP LipschitzUP BorelFunctionUP.
From GT2001 Require Import SobolevVectorMaps.
From Hajlasz2000 Require Import HajlaszLipschitzSets.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysDistortionSet HsysCompactMaps HsysPushSetting HsysPushMeasure
  HsysPushBounds.
From Kolasinski2026 Require Import HsysStructureCutoff HsysStructureSets
  HsysStructureArea HsysStructureReduce HsysStructureDensity
  HsysStructureRectifiable HsysStructureUpsilon HsysStructureIdentities.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Structure.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation hNZZ := (inner_norm_real_norm (hom_inner_productP hZ hZ heZ)).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation NTZ := (real_norm_metric_space hNZ).
Local Notation HZZ := (real_norm_metric_space hNZZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation HN := (@hausdorff_measure R TZ n).
Local Notation KH := (@hsys_compact_maps R n.+1 _ _ hNZZ).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 n.+1).

(** Source for [hsys_3_10]: Kolasiński (2026), 3.10 (lem:structure),
    hsys-michael-simon.tex, lines 717–848. Suppose 3.1 (0 <= h, u a weak
    solution with Borel representatives u and Du, 2 <= n), 0 <= R_0,
    n^{n/2} <= κ, |Du|^n <= κ |J u| L^n almost everywhere on
    U ∩ {x : |u(x)| > R_0}, and 0 < ρ < 1. Then there exist a Borel
    set M ⊆ R^{n+1} ∖ B(0, R_0) with H^n(M) < ∞, countably (H^n, n)
    rectifiable (Option R), an H^n ⌞ M measurable and summable
    θ : M -> [n^{n/2}, ∞) and an H^n ⌞ M measurable X : M -> Ψ_κ such
    that μ_ρ(E) = ∫_{E ∩ M} θ dH^n for Borel sets
    E ⊆ R^{n+1} ∖ B(0, R_0) and Σ_ρ(F) = ∫_M θ F • X dH^n for F ∈ K with
    spt F ∩ B(0, R_0) = ∅. The standing hypotheses [hsys_push_hypotheses]
    of 3.3 and 3.4, which define μ_ρ, are an argument
    (they follow by [hsys_push_hypotheses_of_weak_solution]). *)
Theorem hsys_3_10 (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z)
    (R0 kappa rho : R) (hP : hsys_push_hypotheses u Du rho) :
  (2 <= n)%N -> 0 <= h -> hsys_weak_solution h H u Du ->
  is_borel_function (u : T -> TZ) -> is_borel_function (Du : T -> HXZ) ->
  0 <= R0 -> Num.sqrt (n%:R : R) ^+ n <= kappa ->
  measure_almost_everywhere_on Leb
    (hsys_ball 0 1 `&` [set x | R0 < NZ (u x)])
    [set x | hsys_hom_norm (Du x) ^+ n <= kappa * NZ (hsys_map_J Du x)] ->
  0 < rho < 1 ->
  exists (M : set TZ) (theta : Z -> R) (Xf : Z -> Hom Z Z),
    [/\ borel_set M, M `<=` [set y | R0 < NZ y], (HN M < +oo)%E &
      is_countably_measure_m_rectifiable HN n M] /\
    [/\ forall y, M y -> Num.sqrt (n%:R : R) ^+ n <= theta y,
      is_measure_measurable_function (measure_restrict HN M)
        (real_total_integrand theta),
      summable_real_functions (measure_restrict HN M) theta,
      forall y, M y -> hsys_Psi kappa (Xf y) &
      is_measure_measurable_function (measure_restrict HN M)
        (partial_function_total (fun y => (Xf y : HZZ)))] /\
    (forall E : set NTZ, borel_set E -> E `<=` [set y | R0 < NZ y] ->
      is_measure_integral (measure_restrict HN ((E : set TZ) `&` M))
        (real_total_integrand theta) (hsys_mu_measure hP E)) /\
    (forall G : Z -> Hom Z Z, KH G ->
      closure [set y : NTZ | G y <> 0] `&` [set y | NZ y <= R0] = set0 ->
      is_measure_integral (measure_restrict HN M)
        (real_total_integrand (fun y => theta y * dotH (G y) (Xf y)))
        (hsys_Sigma_value u Du rho G)%:E).
Proof.
move=> hn _ hW hu hDu _ _ hdist hrho.
have hn1 : (1 < n)%N by [].
have [f [Df [hf [_ hfu]]]] := hsys_structure_cutoff hn1 hW.2.1 hrho.
have hp : 1 < (n%:R : R) by rewrite ltr1n.
have [F [hFc [hFm [hFN hFL]]]] := hajlasz_theorem_12_closed_sets hp hf.
have [M [hMb hMA hMf hMN]] := hsys_structure_M hP hn hrho hdist hu hDu hf hfu
  hFc hFm hFN hFL.
have [hbound hfinA] := hsys_structure_image_bound hP hn hrho hdist hu hDu hf
  hfu hFc hFm hFN hFL.
have hHm : is_measure HN := @hausdorff_measure_is_measure R TZ n.
have hME0 : M `<=` [set y | R0 < NZ y].
  by move=> y hy; exact: hsys_structure_image_E0 (hMA y hy).
have hfin y : M y -> finite_set
    (hsys_structure_A u Du R0 kappa rho F `&` [set x | u x = y]).
  move=> hy; have hff := hsys_structure_fibre_finite hn (hMf y hy).
  exact: hff.
exists M, (hsys_structure_theta u Du R0 kappa rho F),
  (hsys_structure_X u Du R0 kappa rho F).
have hmu := hsys_structure_identity_mu hP hn hrho hdist hu hDu hf hfu hFc hFm
  hFN hFL hMb hMf hMN.
split; first split=> //.
- exact: le_lt_trans (measure_mono hHm hMA) hfinA.
- have hr := hsys_structure_M_rectifiable hrho (fun x hx => (hfu x hx).1) hFL
    hMA.
  exact: hr.
split; first split.
- move=> y hy; have hth := hsys_structure_theta_ge (hMA y hy) (hMf y hy).
  exact: hth.
- have htm := hsys_structure_theta_measurable hP hn hrho hdist hu hDu hf hfu
    hFc hFm hFN hFL M.
  exact: htm.
- have [a ha] := hsys_structure_mu_E0_finite R0 hP.
  have hE0 := hmu _ (hsys_structure_E0_borel n R0) (fun y (hy : _) => hy).
  rewrite ha setIidr in hE0; last exact: hME0.
  by exists a.
- move=> y hy; have hX := hsys_structure_X_Psi hn (hMA y hy) (hfin y hy).
  exact: hX.
- have hXm := hsys_structure_X_measurable hP hn hrho hdist hu hDu hf hfu hFc
    hFm hFN hFL (hom_rank_one_baseP heZ heZ) hfin.
  exact: hXm.
split; first exact: hmu.
move=> G hG hspt.
have hS := hsys_structure_identity_Sigma hP hn hrho hdist hu hDu hf hfu hFc
  hFm hFN hFL hMb hMA hMf hMN hG.
apply: hS => y hy.
apply: contrapT => hGy.
have : (closure [set y : NTZ | G y <> 0] `&` [set y | NZ y <= R0]) y.
  by split=> //; apply: subset_closure.
by rewrite hspt.
Qed.

End Structure.
