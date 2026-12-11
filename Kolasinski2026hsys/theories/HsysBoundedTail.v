(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 4.7 (thm:bounded), lines 1115–1149 of the manuscript, after
    the lower mass bound 4.6. The lower mass bound
    μ_ρ' U(a, 1) >= c_0 for a ∈ spt μ_ρ' with dist(a, K_ρ') > 1 and
    |a| - R_0 > 1 is a hypothesis here; it is supplied by 4.6 with r = 1
    for a regular ρ' (4.4, 4.5). The deduction follows the text:

    - the packing argument gives 0 < R_1 < ∞ with spt μ_ρ' ⊆ B(0, R_1)
      (HsysBoundedPacking.v);
    - ψ(y) = γ(|y|) y as in the text (HsysBoundedPsi.v);
    - w = ψ ∘ u | U(0, ρ') belongs to W^{1,n}(U(0, ρ'), R^{n+1}) with
      Dw = Dψ(u) ∘ Du, by the vector form of Gilbarg and Trudinger,
      Lemma 7.5 ([gt_7_5_vector_chain_rule_lp]), applied to the
      components of ψ;
    - μ_ρ'(R^{n+1} \ spt μ_ρ') = 0 by Federer 2.2.5, p. 61
      ([radon_support_complement_null]), and 3.4(1) ([hsys_3_4_1]) yields
      4.7(alt): Du(x) = 0 or |u(x)| <= R_1 for L^n almost all
      x ∈ U(0, ρ');
    - hence Dw = 0 at L^n almost all points of U(0, ρ'), and the
      Poincaré inequality (7.45) of Gilbarg and Trudinger, applied to the
      components of w ([gt_7_45_ball_zero_gradient_constant]), yields
      c ∈ R^{n+1} with w(x) = c for L^n almost all x ∈ U(0, ρ');
    - since u(x) = w(x) whenever |u(x)| >= R_1 + 1,
      |u(x)| <= max {R_1 + 1, |c|} for L^n almost all x ∈ U(0, ρ').

    The formalised form of (7.45) is stated for W^{1,2} of a ball; the
    components of w belong to L^n ⊆ L^2 on the ball (Giusti 2003, §3.4,
    [giusti_3_4_finite_mass_lp_inclusion], for n > 2). See
    docs/divergences.md. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerNormInequalities InnerProductUP HilbertFormCompactness InnerMetric
  HomInner EuclideanHomInnerCharts EuclideanBallVolume
  EuclideanLebesgueDimensions
  NormDifferentialUP NormClassOneUP Distributions SymmetricMultiIndices
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  PartialExtendedOrderLoci MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral MeasureNonnegativeZero SummableRealFunctionUP
  TotalScalarLpUP MeasureSupport RadonSupport RadonMeasureUP
  RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel
  ExtendedRealOrderTopology
  MetricClosedBalls.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevVectorMaps SobolevChainRule PoincareBallZeroGradient
  PotentialMorreyMollification.
From Giusti2003 Require Import SobolevFiniteMassEmbedding
  BoundaryWeakDerivativeRestriction.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysPushSetting HsysPushMeasure HsysDaniellRadon HsysBorelRepresentatives
  HsysBoundedPsi HsysBoundedPacking.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BallRestriction.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation hB r := (@gt_ball_norm_domain_interior R n 0 r).

(** Source for [hsys_vector_sobolev_ball_restrict]: if
    u ∈ W^{1,p}(U(0, 1), R^m) with weak differential Du and 0 < r <= 1,
    then u | U(0, r) ∈ W^{1,p}(U(0, r), R^m) with the same weak
    differential: weak derivatives restrict to open subsets (Giusti 2003,
    10.3, [giusti_10_3_weak_derivative_restrict]) and L^p functions to
    smaller concentric balls ([gt_ball_lp_restriction]). Used for
    w = ψ ∘ u | U(0, ρ') in the proof of 4.7. *)
Lemma hsys_vector_sobolev_ball_restrict (p r : R) (u : X -> Y)
    (Du : X -> Hom X Y) :
  1 <= p -> r <= 1 -> is_vector_sobolev_map (hB 1) p u Du ->
  is_vector_sobolev_map (hB r) p u Du.
Proof.
move=> hp hr [hD hLp]; split.
  move=> i j; exact: (giusti_10_3_weak_derivative_restrict (hB r)
    (hsys_ball_sub hr) (hD i j)).
move=> j; split.
  exact: (gt_ball_lp_restriction hp hr (hLp j).1).1.
by move=> i; exact: (gt_ball_lp_restriction hp hr ((hLp j).2 i)).1.
Qed.

End BallRestriction.

Section BoundedTail.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation ex := (@coordinate_basis R n).
Local Notation ez := (@coordinate_basis R n.+1).
Local Notation NX := (inner_norm hX).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation T := (inner_metric_space hX).
Local Notation NTZ := (real_norm_metric_space hNZ).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation hB r := (@gt_ball_norm_domain_interior R n 0 r).
Local Notation lam r := (measure_restrict Leb (hsys_ball 0 r : set T)).
Local Notation hlam r := (measure_restrict_is_measure hLeb
  (hsys_ball 0 r : set T)).

Variables (u : X -> Z) (Du : X -> Hom X Z) (rho' : R).
Hypothesis hP : hsys_push_hypotheses u Du rho'.
Local Notation mu := (hsys_mu_measure hP).

Let hmu : is_measure mu := hsys_daniell_radon_is_measure _.
Let hmur : is_radon_measure mu := hsys_daniell_radon_radon _.

(** Source for [hsys_4_7_support_bounded]: Kolasiński (2026), proof of
    4.7, lines 1116–1135: if K is compact, c_0 > 0, and
    μ_ρ' U(a, 1) >= c_0 whenever a ∈ spt μ_ρ', dist(a, K) > 1 and
    |a| - R_0 > 1 (the conclusion of 4.6 with r = 1, here with
    dist(a, K) > 1 written as |a - k| > 1 for k ∈ K), then there is
    0 < R_1 < ∞ with spt μ_ρ' ⊆ B(0, R_1). The set
    W = {y : |y| <= R_0 + 1} ∪ {y : |y - k| <= 1 for some k ∈ K} is
    bounded since K is compact. *)
Theorem hsys_4_7_support_bounded (K : set NTZ) (R0 c0 : R) :
  compact K -> 0 < c0 ->
  (forall a : Z, measure_support mu a ->
    (forall k, K k -> 1 < NZ (a - k)) -> R0 + 1 < NZ a ->
    (c0%:E <= mu [set y : NTZ | (NZ (y - a) < 1)%R])%E) ->
  exists R1 : R, 0 < R1 /\ forall a, measure_support mu a -> NZ a <= R1.
Proof.
move=> hK hc0 hlow.
have [M [hM0 hMK]] := hsys_compact_norm_bounded hK.
pose W := [set y : Z | NZ y <= R0 + 1] `|`
  [set y : Z | exists2 k, K k & NZ (y - k) <= 1].
have hW y : W y -> NZ y <= Num.max (R0 + 1) (M + 1).
  case=> [hy|[k hk hyk]]; rewrite le_max; apply/orP; first by left.
  right; have e : y = (y - k) + k by rewrite subrK.
  rewrite e; apply: le_trans (inner_norm_triangle hZ _ _) _.
  by have := hMK k hk; lra.
have hball (a : Z) : measure_measurable mu [set y : NTZ | NZ (y - a) < 1].
  apply: (borel_regular_borel_measurable hmu (radon_borel_regular hmu hmur)).
  have -> : [set y : NTZ | NZ (y - a) < 1] = [set y | mdist (a : NTZ) y < 1].
    apply/seteqP; split=> y /=; rewrite real_norm_metric_distanceE;
      by rewrite -opprB inner_normN.
  exact/open_borel_set/metric_open_ball_open.
apply: (hsys_support_packing hmu hball (hsys_mu_measure_finite hP) hc0 hW).
move=> a ha hWa; apply: hlow => //.
  move=> k hk; rewrite ltNge; apply/negP => hle; apply: hWa; right.
  by exists k.
by rewrite ltNge; apply/negP => hle; apply: hWa; left.
Qed.

(** Source for [hsys_4_7_alt]: Kolasiński (2026), 4.7(alt): if
    spt μ_ρ' ⊆ B(0, R_1), then Du(x) = 0 or |u(x)| <= R_1 for L^n almost
    all x ∈ U(0, ρ'). Since μ_ρ'(R^{n+1} \ spt μ_ρ') = 0 (Federer 2.2.5,
    p. 61), 3.4(1) gives ∫_{U(0,ρ') ∩ u^{-1}[R^{n+1} \ spt μ_ρ']} |Du|^n
    dL^n = 0, so |Du| = 0 at L^n almost all points of
    U(0, ρ') ∩ u^{-1}[R^{n+1} \ spt μ_ρ'] (Federer 2.4.12, p. 87,
    [nonnegative_integral_zero_almost_equal]). *)
Theorem hsys_4_7_alt (R1 : R) : (0 < n)%N ->
  (forall a, measure_support mu a -> NZ a <= R1) ->
  measure_almost_everywhere_on Leb (hsys_ball 0 rho')
    [set x | Du x = 0 \/ NZ (u x) <= R1].
Proof.
move=> hn hspt.
pose E : set NTZ := ~` measure_support mu.
have hEb : borel_set E.
  exact/open_borel_set/closed_openC/measure_support_closed.
have hI := hsys_3_4_1 hP hEb.
have hnull : mu E = 0 := radon_support_complement_null hmu hmur.
rewrite hnull in hI.
pose f := real_total_integrand (fun x : T => hsys_hom_norm (Du x) ^+ n).
have hpos : measure_almost_everywhere (lam rho')
    (partial_extended_nonnegative_locus (partial_function_zero_extension
      (0 : extended_real_line R) ((u : T -> NTZ) @^-1` E) f)).
  apply: (measure_null_subset (hlam rho') _ (measure_empty (hlam rho'))).
  move=> x; apply.
  have [hx'|hx'] := pselect (E (u x)).
    exists (hsys_hom_norm (Du x) ^+ n)%:E; split.
      apply/partial_function_zero_extension_graph; left; split=> //.
      exact/real_total_integrand_graph.
    by rewrite lee_fin exprn_ge0 // hsys_hom_norm_ge0.
  exists 0; split=> //.
  by apply/partial_function_zero_extension_graph; right.
have hAE := nonnegative_integral_zero_almost_equal (hlam rho') hI hpos.
apply: (measure_null_subset (hlam rho') _ hAE) => x hnP hag; apply: hnP.
have [hx'|hx'] := pselect (E (u x)); last first.
  right; apply: hspt; apply: contrapT => hns; exact: hx' hns.
left; case: hag => z [hz1 hz2].
have e0 : z = 0 by rewrite -hz2.
case/partial_function_zero_extension_graph: hz1 => [[_ hz1]|[hn' _]] //.
have e1 := (real_total_integrand_graph _ _ _).1 hz1.
have e2 : hsys_hom_norm (Du x) ^+ n = 0 by apply: EFin_inj; rewrite e1 e0.
move: e2 => /eqP; rewrite expf_eq0 hn /= => /eqP e3.
apply/eqP; rewrite -(inner_norm_eq0 (euclidean_hom_inner_productP R n n.+1)).
by apply/eqP; exact: e3.
Qed.

(** Source for [hsys_lp_two_of_lp_n]: on U(0, r), L^n ⊆ L^2 for n >= 2
    (Giusti 2003, §3.4, p. 95, [giusti_3_4_finite_mass_lp_inclusion],
    since L^n(U(0, r)) = α(n) r^n < ∞; for n = 2 the spaces coincide). *)
Lemma hsys_lp_two_of_lp_n (r : R) (g : X -> R) : (2 <= n)%N -> 0 < r ->
  total_scalar_lp (lam r) (n%:R)%:E g -> total_scalar_lp (lam r) 2%:E g.
Proof.
move=> hn hr hg.
have [e2|hn2] := eqVneq n 2%N.
  have e : (n%:R : R) = 2 by rewrite e2.
  by rewrite -e.
have hlt : (2 : R) < n%:R.
  by rewrite ltr_nat ltn_neqAle eq_sym hn2.
pose mass := euclidean_unit_ball_volume R n * r ^+ n.
have hmass0 : 0 <= mass.
  apply: mulr_ge0; last exact/exprn_ge0/ltW.
  exact: ltW (euclidean_unit_ball_volumeE R n).2.
have hmassE : lam r setT = mass%:E.
  by rewrite /measure_restrict setIT hsys_ball_lebesgue.
by have [] := giusti_3_4_finite_mass_lp_inclusion (hlam r) hmass0 hmassE
  (ler1n R 2) hlt hg.
Qed.

(** Source for [hsys_4_7_from_lower_mass]: Kolasiński (2026), proof of
    4.7, lines 1115–1149, after the lower mass bound: suppose u is a
    weak solution of the H-system with Borel representatives u and Du as
    in 3.1, 2 <= n, 0 < ρ < ρ' <= 1, K is compact, c_0 > 0, and
    μ_ρ' U(a, 1) >= c_0 whenever a ∈ spt μ_ρ', |a - k| > 1 for k ∈ K and
    |a| - R_0 > 1 (4.6 with r = 1). Then u ∈ L^∞(U(0, ρ), R^{n+1}). *)
Theorem hsys_4_7_from_lower_mass (h : R) (H : Z -> R) (rho : R)
    (K : set NTZ) (R0 c0 : R) :
  (2 <= n)%N -> hsys_weak_solution h H u Du -> 0 < rho -> rho < rho' ->
  rho' <= 1 -> compact K -> 0 < c0 ->
  (forall a : Z, measure_support mu a ->
    (forall k, K k -> 1 < NZ (a - k)) -> R0 + 1 < NZ a ->
    (c0%:E <= mu [set y : NTZ | (NZ (y - a) < 1)%R])%E) ->
  hsys_essentially_bounded (hsys_ball 0 rho) u.
Proof.
move=> hn [_ [hS _]] hr hrr hr1 hK hc0 hlow.
have hn0 : (0 < n)%N by apply: leq_trans hn.
have hr' : 0 < rho' := lt_trans hr hrr.
have [R1 [hR1 hspt]] := hsys_4_7_support_bounded hK hc0 hlow.
have [gamma [Dpsi [_ [hg0 hg1] _ hfield [hbound hzero]]]] :=
  @hsys_4_7_psi R n.+1 R1 hR1.
have hp1 : 1 <= (n%:R : R) by rewrite ler1n.
have hS' := hsys_vector_sobolev_ball_restrict hp1 hr1 hS.
have hf0 j : gamma (NZ 0) * (0 : Z) j = 0 by rewrite ffunE mulr0.
have hchain j := gt_7_5_vector_chain_rule_lp (hfield j) (hbound j) (hf0 j)
  hp1 hS'.
have halt := hsys_4_7_alt hn0 hspt.
have halt' : measure_almost_everywhere (lam rho')
    [set x | Du x = 0 \/ NZ (u x) <= R1] by [].
have hz j i : measure_almost_everywhere (lam rho')
    [set x | Dpsi j (u x) (Du x (ex i)) = 0].
  apply: (measure_almost_everywhere_mono (hlam rho') _ halt') => x.
  move=> /= [e|hx]; first by rewrite e hom_zeroE linear0.
  by rewrite hzero // hom_zeroE.
have hconst j : exists k : R, measure_almost_everywhere (lam rho')
    [set x | gamma (NZ (u x)) * u x j = k].
  have [hL hD] := hchain j.
  apply: (gt_7_45_ball_zero_gradient_constant hn0 hr'
    (hsys_lp_two_of_lp_n hn hr' hL)) => [i|i]; last exact: hz.
  split; first exact: (hsys_lp_two_of_lp_n hn hr' (hD i).2).
  exact: (hD i).1.
have [cf hcf] := choice hconst.
pose c : Z := [ffun j => cf j].
have hall := measure_almost_everywhere_countable (hlam rho') (countableP setT)
  (fun j _ => hcf j).
exists (Num.max (R1 + 1) (NZ c)).
apply: (measure_null_subset hLeb _ hall) => x [hx hnx]; split.
  exact: hsys_ball_sub (ltW hrr) _ hx.
move=> hw; apply: hnx; rewrite /= le_max; apply/orP.
have [hge|hlt] := leP (R1 + 1) (NZ (u x)); last by left; exact: ltW.
right; suff -> : u x = c by [].
apply/ffunP => j; rewrite ffunE -(hw j Logic.I) /= hg1 ?mul1r //.
Qed.

End BoundedTail.
