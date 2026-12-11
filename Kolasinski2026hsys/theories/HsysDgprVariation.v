(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    4.1 (mr:DGPR) with the variation measure of 3.2: if ν is a linear
    functional on K(R^d, R^d) satisfying 4.1(1), then ν satisfies the
    hypothesis imposed on T in 3.2 with W = R^d, ‖ν‖(R^d) equals the
    supremum 4.1(1) by 3.2(2), and 4.1(3),

      ∫_M ϑ dH^m <= Γ H^m(M)^{1/m} ‖ν‖(R^d),

    holds under the hypotheses of 4.1 together with the countable
    (H^m, m) rectifiability of M (Option R, docs/divergences.md). The
    inequality is deduced from [hsys_4_1_bound] (HsysDgpr.v) with
    B = ‖ν‖(R^d). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerProductUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates LinearBasis HomInner InnerConvex InnerMetric
  EuclideanHomInnerCharts PartialFunctionUP PartialFunctionBasic MeasureUP
  MeasureRestriction
  MeasurableFunctionUP MeasureIntegralUP SummableRealFunctionUP
  FunctionLatticeUP CompactSupportFunctionUP NormDifferentialUP
  SmoothFunctionSpaceUP SmoothTestSpaces SmoothTestEvaluation
  HausdorffMeasure RectifiableSetUP TopologicalBorel RealPower
  ExtendedSupremumUP.
From DPGPR Require Import DgprSingularValue DgprMainVariation.
From Kolasinski2026 Require Import HsysCompactMaps HsysVariationMeasureUP
  HsysVariationMeasure HsysDgpr.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DgprVariation.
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
Local Notation dotH := (@euclidean_hom_inner_product R d d).
Local Notation hE := (hsys_smooth_laws R d).
Local Notation DT := (smooth_test_space hE).
Local Notation tv := (smooth_test_value hE).
Local Notation Q := (hsys_compact_maps hN).

(** Source for [hsys_4_1_variation_hypotheses]: Kolasiński (2026), 4.1,
    after (1): if f ∈ K(R^d)^+, sup f > 0, ξ ∈ K(R^d, R^d) and
    |ξ| <= f, then |(sup f)^{-1} ξ| <= 1; hence ν satisfies the
    hypothesis imposed on T in 3.2, with W = R^d. Here sup f is replaced
    by an upper bound c >= 1 of f ([dgpr_compact_function_bounded],
    Federer 2.5.13). *)
Lemma hsys_4_1_variation_hypotheses (nu : (X -> X) -> R) :
  hsys_compact_linear hN nu ->
  (exists B : R, forall g, Q g -> (forall y, N (g y) <= 1) -> nu g <= B) ->
  hsys_variation_hypotheses hN nu.
Proof.
move=> hnu [B hB]; split=> // f hf.
have [c0 hc0] := dgpr_compact_function_bounded hf.
pose c := Num.max c0 1.
have hc1 : 1 <= c by rewrite le_max lexx orbT.
have hc : 0 < c := lt_le_trans ltr01 hc1.
exists (c * B) => xi hxi hle.
have e : xi = (fun y => c *: (c^-1 *: xi y)).
  by apply: funext => y; rewrite scalerA mulfV ?gt_eqF // scale1r.
rewrite e (hsys_compact_linear_scale hnu); last exact: hsys_compact_maps_scale.
rewrite ler_pM2l //; apply: hB; first exact: hsys_compact_maps_scale.
move=> y; rewrite inner_normZ ger0_norm; last by rewrite invr_ge0 ltW.
rewrite ler_pdivrMl // mulr1; apply: le_trans (hle y) _.
by apply: le_trans (hc0 y) _; rewrite le_max lexx.
Qed.

(** Source for [hsys_4_1_total_variation]: Kolasiński (2026), 4.1:
    ‖ν‖(R^d) equals the supremum in 4.1(1), by 3.2(2)
    ([hsys_3_2_2]); in particular it is a real number at most every
    upper bound B of the numbers ν(g) with |g| <= 1. *)
Lemma hsys_4_1_total_variation (nu : (X -> X) -> R)
    (hnu : hsys_variation_hypotheses hN nu) (B : R) :
  (forall g, Q g -> (forall y, N (g y) <= 1) -> nu g <= B) ->
  is_extended_supremum
    [set nu g | g in Q `&` [set g | forall y, N (g y) <= 1]]
    (hsys_variation_measure hnu setT) /\
  (hsys_variation_measure hnu setT <= B%:E)%E.
Proof.
move=> hB; have [_ hsup] := hsys_3_2_2 hnu; split => //.
apply: (extended_supremum_least hsup) => _ [g [hg hg1] <-].
by rewrite lee_fin; exact: hB.
Qed.

(** Source for [hsys_4_1]: Kolasiński (2026), 4.1, the inequality
    4.1(3), ∫_M ϑ dH^m <= Γ H^m(M)^{1/m} ‖ν‖(R^d), for d, m, Ψ, λ, Λ, M,
    ϑ, X, ζ and ν as in 4.1, with the additional hypothesis that M is
    countably (H^m, m) rectifiable (Option R, docs/divergences.md);
    λ and Λ are bounds for σ_m and σ_1 on Ψ, Γ = [hsys_dgpr_constant]
    d λ Λ, ‖ν‖ is the variation measure of 3.2 ([hsys_variation_measure],
    for any proof [hnu] of the hypotheses of 3.2, which follow from
    4.1(1) by [hsys_4_1_variation_hypotheses]), and 4.1(2) is stated
    for every g ∈ D(R^d, R^d). Deduced from [hsys_4_1_bound] with
    B = ‖ν‖(R^d), using 3.2(2). *)
Theorem hsys_4_1 (Psi : set HT) (lam Lam : R) (M : set RnM)
    (vartheta : X -> R) (Xf : X -> Hom X X) (nu : (X -> X) -> R)
    (hnu : hsys_variation_hypotheses hN nu) (a : R) :
  (exists A, Psi A) -> compact Psi -> is_inner_convex Psi -> 0 < lam ->
  (forall A, Psi A -> lam <= dgpr_sv BX BX heX hm A) ->
  (forall A, Psi A -> dgpr_sv BX BX heX (hsys_dim_one hm) A <= Lam) ->
  borel_set M -> (HK M < +oo)%E -> is_countably_measure_m_rectifiable HK m M ->
  (forall x, M x -> 0 <= vartheta x) ->
  summable_real_functions (measure_restrict HK M) vartheta ->
  (forall x, M x -> Psi (Xf x)) ->
  is_measure_measurable_function (measure_restrict HK M)
    (partial_function_total (fun x => (Xf x : HT))) ->
  (exists B : R, forall g, Q g -> (forall y, N (g y) <= 1) -> nu g <= B) ->
  (forall (g : DT) (Dg : X -> Hom X X),
    (forall x, has_norm_differential N N setT (tv g) x (Dg x)) ->
    is_measure_integral (measure_restrict HK M)
      (real_total_integrand (fun x => vartheta x * dotH (Dg x) (Xf x)))
      (- nu (tv g))%:E) ->
  is_measure_integral (measure_restrict HK M) (real_total_integrand vartheta)
    a%:E ->
  (a%:E <= (hsys_dgpr_constant d lam Lam * real_power (fine (HK M)) m%:R^-1)%:E
    * hsys_variation_measure hnu setT)%E.
Proof.
move=> hne hK hconv hlam hsv hsv1 hMb hMf hMr htheta hsum hXv hXm [B hB] hz ha.
have [hsup hle] := hsys_4_1_total_variation hnu hB.
have hm0 : is_measure (hsys_variation_measure hnu).
  exact: hsys_variation_measure_is_measure.
have h0 := measure_nonnegative hm0 setT.
have hfin : hsys_variation_measure hnu setT \is a fin_num.
  by rewrite ge0_fin_numE // (le_lt_trans hle) ?ltry.
pose b := fine (hsys_variation_measure hnu setT).
have hb : forall g, Q g -> (forall y, N (g y) <= 1) -> nu g <= b.
  move=> g hg hg1; rewrite -lee_fin /b fineK //.
  by apply: (extended_supremum_upper hsup); exists g.
have := hsys_4_1_bound hne hK hconv hlam hsv hsv1 hMb hMf hMr htheta hsum
  hXv hXm (hsys_variation_linear hnu) hb hz ha.
by rewrite -lee_fin EFinM /b fineK.
Qed.

End DgprVariation.
