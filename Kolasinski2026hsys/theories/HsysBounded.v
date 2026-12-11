(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    4.7 (thm:bounded), lines 1102–1149 of the manuscript: assembly of the
    proof from the first part of the text ("By 3.6 there is a regular ρ'
    with ρ < ρ' < 1"), 4.6 with r = 1, and the part of the proof after
    the lower mass bound ([hsys_4_7_from_lower_mass]).

    [hsys_4_7_from_regular_radii] takes the existence of regular radii
    (the second part of 3.6, in the form of the first sentence of the
    proof of 4.7) as a hypothesis, for Borel representatives u and Du as
    in 3.1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP HilbertFormCompactness InnerMetric HomInner
  EuclideanLebesgueDimensions PartialFunctionUP MeasureUP MeasureAlmostUP
  BorelFunctionUP MeasureSupport.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysPushSetting HsysPushSummable HsysRegular HsysBoundedTail
  HsysBorelRepresentatives HsysLowerMassSetup HsysLowerMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Bounded.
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
Local Notation sqn := (Num.sqrt (n%:R : R)).

(** Source for [hsys_4_7_from_regular_radii]: Kolasiński (2026), proof of
    4.7, lines 1113–1149: let 0 < ρ < 1; take a regular ρ' with
    ρ < ρ' < 1 (by 3.6 in the text; here the hypothesis), let
    K = K_ρ', which is compact (3.7), and
    c_0 = (4 n^{1/2} Γ_κ)^{-n} min{1, h^{-1}}^n > 0. If a ∈ spt μ_ρ',
    dist(a, K) > 1 and |a| - R_0 > 1, then μ_ρ' U(a, 1) >= c_0 by 4.6
    with r = 1; the rest of the proof is [hsys_4_7_from_lower_mass]. The
    reduction to Borel representatives is [hsys_4_7_of_borel]. *)
Theorem hsys_4_7_from_regular_radii :
  (forall (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z),
    (2 <= n)%N -> 0 <= h -> hsys_weak_solution h H u Du ->
    is_borel_function (u : T -> TZ) -> is_borel_function (Du : T -> HXZ) ->
    forall rho : R, 0 < rho -> rho < 1 ->
      exists rho', rho < rho' /\ hsys_regular H u Du rho') ->
  @hsys_theorem_4_7_statement R n.
Proof.
move=> hreg; apply: hsys_4_7_of_borel.
move=> h H u Du R0 kappa hn hh hW hu hDu hR0 hk hd rho /andP[hr0 hr1].
have [rho' [hrr [/andP[hr0' hr1'] [v hv]]]] :=
  hreg h H u Du hn hh hW hu hDu rho hr0 hr1.
have hn0 : (0 < n)%N by apply: leq_trans hn.
have hP := hsys_push_hypotheses_of_weak_solution hn0 hW hu hDu (ltW hr1').
pose c0 := (4 * sqn * hsys_Gamma n kappa)^-1 ^+ n * hsys_min_inv 1 h ^+ n.
have hc0 : 0 < c0.
  have hs0 : 0 < sqn by rewrite sqrtr_gt0 ltr0n.
  rewrite /c0 mulr_gt0 // exprn_gt0 //; last exact: hsys_min_inv_gt0.
  by rewrite invr_gt0 !mulr_gt0 // hsys_Gamma_gt0.
apply: (hsys_4_7_from_lower_mass (hP := hP) (K := hsys_K v rho') (R0 := R0)
  hn hW hr0 hrr (ltW hr1') (hsys_K_compact_norm hv) hc0).
move=> a ha haK haR.
apply: (hsys_4_6 hn hh hW hu hDu hR0 hk hd _ hv ha ltr01).
- by rewrite hr0' hr1'.
- by move=> k hkK; exact: ltW (haK k hkK).
- by rewrite lerBrDl; exact: ltW.
Qed.

End Bounded.
