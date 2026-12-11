(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.6 (lem:sphere), the test map ψ:

    - the function mapping x onto ω(|x|) is of class ∞ with compact
      support in U, and its gradient at x is -ϱ(|x|) |x|^{-1} x, which
      is 0 at x = 0 (the radial function [hsys_radial] of
      HsysRadialCutoff.v with centre 0, Federer 3.1.11, p. 220);
    - g ∘ u ∈ W^{1,n}(U, R^{n+1}) and D(g ∘ u) = Dg(u) ∘ Du, by
      Gilbarg and Trudinger, Lemma 7.5, p. 151, applied to the
      coordinates of g ([gt_7_5_vector_chain_rule_lp_bounded]);
    - ψ(x) = ω(|x|) g(u(x)) belongs to W^{1,n}_0(U, R^{n+1}) ∩
      L^∞(U, R^{n+1}), by (7.18), p. 150, and §7.5, p. 154, of
      Gilbarg and Trudinger ([gt_7_5_vector_cutoff_product]), with
      Dψ = ω(|·|) Dg(u) ∘ Du + Dω(|·|) · g(u).

    U = U(0, 1). The function ω is any function with the properties of
    [hsys_sphere_omega] (HsysSphereOmega.v). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP HilbertFormCompactness InnerMetric HomInner
  EuclideanHomInnerCharts EuclideanLebesgueDimensions MeasureUP MeasureBasic
  MeasureRestriction MeasureAlmostUP MetricClosedBalls RadonMeasureUP
  EuclideanClosedBallCompact EuclideanLebesgueCompactInner NormDifferentialUP
  NormClassOneUP
  NormOpenDomainLaws NormClassOneComposition NormClassOneLinear
  NormClassOneRestriction RealCurveDerivativeUP ContinuousMultilinearUP
  ContinuousMultilinearSealed NormRegularity NormRegularityOperations
  DifferentialGradientUP EuclideanScalarCoordinateMaps
  EuclideanCoordinateMetric OperatorNormUP OperatorNorm HomOperatorNorm
  BorelFunctionUP TopologicalBorel.
From GT2001 Require Import SobolevVectorMaps PotentialMorreyMollification
  SobolevChainRule SobolevCutoffProduct.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysPushCutoffs HsysRadialCutoff HsysC1c.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RadialOmega.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation hNX := (inner_norm_real_norm hX).
Local Notation dotX := (@euclidean_inner_product R n).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space hNX).

Variables (omega rho : R -> R) (a b : R).
Hypotheses (ha : 0 < a) (hb : b < 1).
Hypothesis homega : norm_class_all_orders GS GS (fun _ => True)
  (omega : R^o -> R^o).
Hypothesis hd : forall t, has_real_curve_derivative omega t (- rho t).
Hypothesis hz : forall t, b <= t -> omega t = 0.
Hypothesis hc : forall t, t <= a -> omega t = omega 0.

Local Notation zeta := (fun x : X => omega (NX x)).
Local Notation Dzeta := (hsys_radial_differential (fun t => - rho t) 0).

(** Source for [hsys_omega_radial]: the function mapping x onto ω(|x|)
    is the radial function φ(x) = ω(|x - 0|) of [hsys_radial]. *)
Lemma hsys_omega_radial : zeta = hsys_radial omega (0 : X).
Proof. by apply: funext => x; rewrite /hsys_radial subr0. Qed.

(** Source for [hsys_omega_radial_all_orders]: Kolasiński (2026), proof
    of 3.6: the function mapping x onto ω(|x|) is of class ∞ (Federer
    3.1.11, p. 220), since ω is of class ∞ and constant on
    {t : t <= a}, a > 0 ([hsys_radial_all_orders]). *)
Lemma hsys_omega_radial_all_orders :
  norm_class_all_orders hNX GS setT (zeta : X -> R^o).
Proof.
by rewrite hsys_omega_radial; exact: hsys_radial_all_orders ha homega hc.
Qed.

(** Source for [hsys_omega_radial_class_one]: the differential of
    [x ↦ ω(|x|)] is Dζ(x)(w) = -ϱ(|x|) |x|^{-1} x • w (Federer 3.1.1,
    p. 210, [hsys_radial_class_one_field]). *)
Lemma hsys_omega_radial_class_one :
  is_norm_class_one_field NX NS setT zeta Dzeta.
Proof.
rewrite hsys_omega_radial; exact: hsys_radial_class_one_field ha homega hd hc.
Qed.

(** Source for [hsys_omega_radial_gradient]: Kolasiński (2026), proof of
    3.6: the gradient (Federer 3.1.1, p. 209) of [x ↦ ω(|x|)] at x equals
    -ϱ(|x|) |x|^{-1} x; at x = 0 this is 0
    ([hsys_omega_radial_gradient_centre]). *)
Lemma hsys_omega_radial_gradient (x : X) :
  is_differential_gradient dotX (Dzeta x) (- rho (NX x) *: ((NX x)^-1 *: x)).
Proof.
have h := hsys_radial_gradient_pairing (fun t => - rho t) 0 x.
by move: h; rewrite /hsys_radial_gradient subr0 scalerA.
Qed.

(** Source for [hsys_omega_radial_gradient_centre]: Kolasiński (2026),
    proof of 3.6: the gradient of [x ↦ ω(|x|)] at 0 is 0. *)
Lemma hsys_omega_radial_gradient_centre :
  - rho (NX 0) *: ((NX (0 : X))^-1 *: (0 : X)) = 0.
Proof. by rewrite !scaler0. Qed.

(** Source for [hsys_omega_radial_support]: Kolasiński (2026), proof of
    3.6: [x ↦ ω(|x|)] has compact support in U = U(0, 1): it vanishes
    outside the compact ball K = {x : |x| <= b} (Federer 1.7.1, p. 28,
    [hsys_ball_compact]), and K ⊆ U since b < 1. *)
Lemma hsys_omega_radial_support :
  [/\ compact [set x : XT | NX x <= b],
    [set x : XT | NX x <= b] `<=` [set x : XT | NX (x - 0) < 1] &
    forall x : XT, ~ [set x : XT | NX x <= b] x -> zeta x = 0].
Proof.
split.
- exact: hsys_ball_compact.
- by move=> x /= hx; rewrite subr0; exact: le_lt_trans hx hb.
- move=> x /= hx; apply: hz; rewrite leNgt in hx.
  by apply: ltW; apply/negPn/negP.
Qed.

End RadialOmega.

Section TestFunction.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation NX := (inner_norm hX).
Local Notation NZ := (inner_norm hZ).
Local Notation hNX := (inner_norm_real_norm hX).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation NZZ := (hom_norm hZ hZ heZ).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation U := (hsys_ball 0 1).
Local Notation hU := (@gt_ball_norm_domain_interior R n 0 1).

(** Source for [hsys_unit_ball_mass]: U = U(0, 1) has finite Lebesgue
    measure, since U ⊆ B(0, 1), which is compact, and L^n is a Radon
    measure (Federer 2.7.16(1), pp. 134–135, and 2.7.14, p. 131), hence
    finite on compact sets (Federer 2.2.5, p. 62). *)
Lemma hsys_unit_ball_mass :
  exists mass : R, 0 <= mass /\
    measure_restrict Leb (U : set T) setT = mass%:E.
Proof.
have hLm := euclidean_lebesgue_is_measure R n.
have hK := @euclidean_closed_metric_ball_compact R n (0 : T) 1.
have hfin := radon_compact_finite (euclidean_lebesgue_radon R n) hK.
have hsub : (U : set T) `&` setT `<=` metric_closed_ball (0 : T) 1.
  move=> x [hx _]; rewrite /metric_closed_ball /= metric_sym.
  rewrite inner_metric_distanceE; exact: ltW hx.
have h0 := measure_nonnegative hLm ((U : set T) `&` setT).
have hle := measure_mono hLm hsub.
have hf : Leb ((U : set T) `&` setT) \is a fin_num.
  by rewrite ge0_fin_numE // (le_lt_trans hle hfin).
exists (fine (Leb ((U : set T) `&` setT))); split.
  by rewrite fine_ge0.
by rewrite /measure_restrict fineK.
Qed.

Variables (g : Z -> Z) (Dg : Z -> Hom Z Z).
Hypothesis hg : hsys_C1c g Dg.

(** Source for [hsys_hom_apply_le]: Kolasiński (2026), 2.1:
    |A(v)| <= ||A|| |v| <= |A| |v| for A ∈ Hom(R^{n+1}, R^{n+1})
    (Federer 1.7.6, p. 33, and 1.7.9, p. 35). *)
Lemma hsys_hom_apply_le (A : Hom Z Z) (v : Z) : NZ (A v) <= NZZ A * NZ v.
Proof.
apply: le_trans (linear_operator_norm_bound hZ hZ heZ (hom_as_linear A) v) _.
apply: ler_wpM2r; first exact: inner_norm_nonnegative.
exact: (hom_operator_norm_comparison hZ hZ heZ A).1.
Qed.

(** Source for [hsys_C1c_coordinate]: Federer 3.1.1(2), p. 210: the
    coordinate [y ↦ g(y)_j] of g ∈ C^1_c(R^{n+1}, R^{n+1}) is of class 1
    with differential e_j^* ∘ Dg(y), the composite with the bounded
    linear coordinate map ([norm_class_one_composite_field]). *)
Lemma hsys_C1c_coordinate (j : 'I_n.+1) :
  is_norm_class_one_field NZ NS setT (fun y => g y j)
    (fun y => hom_comp (euclidean_scalar_coordinate_map j) (Dg y)).
Proof.
have hl := norm_class_one_linear_field hNZ GS (A := setT)
  (fun x _ => norm_full_domain_interior NZ x)
  (euclidean_scalar_coordinate_bounded j).
have hc := norm_class_one_composite_field hNZ hNZ GS hg.1 hl.
exact: (norm_class_one_field_open_restriction (B := setT)
  (fun _ _ => conj Logic.I Logic.I)
  (fun x _ => norm_full_domain_interior NZ x) hc).
Qed.

Variables (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z).
Hypothesis hn2 : (2 <= n)%N.
Hypothesis hW : hsys_weak_solution h H u Du.

(** Source for [hsys_compose_sobolev]: Kolasiński (2026), proof of 3.6:
    g ∘ u ∈ W^{1,n}(U, R^{n+1}) and D(g ∘ u) = Dg(u) ∘ Du; cf.
    Gilbarg and Trudinger, Lemma 7.5, p. 151, applied to each
    coordinate g_j, which is bounded and has bounded partial
    derivatives, U having finite measure. *)
Theorem hsys_compose_sobolev :
  is_vector_sobolev_map hU n%:R (fun x => g (u x))
    (fun x => hom_comp (Dg (u x)) (Du x)).
Proof.
have [mass [hmass0 hmass]] := hsys_unit_ball_mass.
have hp : 1 <= n%:R :> R by rewrite ler1n; exact: leq_trans hn2.
have hM y (j k : 'I_n.+1) : `|hom_comp (euclidean_scalar_coordinate_map j)
    (Dg y) (@coordinate_basis R n.+1 k)| <= hsys_C1c_norm g Dg.
  rewrite hom_compE.
  apply: le_trans (euclidean_coordinate_norm_bound j _) _.
  apply: le_trans (hsys_hom_apply_le _ _) _.
  rewrite euclidean_coordinate_unit_norm mulr1.
  exact: (hsys_C1c_sup_differential_bound hg y).
have hB y (j : 'I_n.+1) : `|g y j| <= hsys_C1c_norm g Dg.
  apply: le_trans (euclidean_coordinate_norm_bound j _) _.
  exact: (hsys_C1c_sup_bound hg y).
have hc j := gt_7_5_vector_chain_rule_lp_bounded (hsys_C1c_coordinate j)
  (hM^~ j) (hB^~ j) hp hmass0 hmass hW.2.1.
split.
  move=> i j; have [_ hi] := hc j; have [hw _] := hi i.
  exact: hw.
move=> j; have [hl hi] := hc j; split; first exact: hl.
by move=> i; have [_ hli] := hi i; exact: hli.
Qed.

Variables (omega rho : R -> R) (a b : R).
Hypotheses (ha : 0 < a) (hb : b < 1).
Hypothesis homega : norm_class_all_orders GS GS (fun _ => True)
  (omega : R^o -> R^o).
Hypothesis hd : forall t, has_real_curve_derivative omega t (- rho t).
Hypothesis hz : forall t, b <= t -> omega t = 0.
Hypothesis hc : forall t, t <= a -> omega t = omega 0.
Hypothesis homegaB : exists M : R, forall t, `|omega t| <= M.

Local Notation zeta := (fun x : X => omega (NX x)).
Local Notation Dzeta := (hsys_radial_differential (fun t => - rho t) 0).

(** Source for [hsys_sphere_psi_differential]: Kolasiński (2026), proof
    of 3.6: Dψ = ω(|·|) Dg(u) ∘ Du + Dω(|·|) · g(u), the differential of
    the product (7.18), p. 150, of Gilbarg and Trudinger, in the form
    of 2.1 ([gt_7_5_cutoff_product_differential]). *)
Definition hsys_sphere_psi_differential (x : X) : Hom X Z :=
  gt_7_5_cutoff_product_differential zeta Dzeta (fun x => g (u x))
    (fun x => hom_comp (Dg (u x)) (Du x)) x.

(** Source for [hsys_sphere_psi]: Kolasiński (2026), proof of 3.6: the
    map ψ given by ψ(x) = ω(|x|) g(u(x)) belongs to
    W^{1,n}_0(U, R^{n+1}) ∩ L^∞(U, R^{n+1}), with the weak differential
    [hsys_sphere_psi_differential]; |ψ| <= sup |ω| sup |g|. *)
Theorem hsys_sphere_psi :
  is_vector_zero_trace_sobolev_map hU n%:R (fun x => zeta x *: g (u x))
    hsys_sphere_psi_differential /\
  hsys_essentially_bounded U (fun x => zeta x *: g (u x)).
Proof.
have [mass [hmass0 hmass]] := hsys_unit_ball_mass.
have hp : 1 < n%:R :> R by rewrite ltr1n.
have [hK hKU hK0] := hsys_omega_radial_support n hb hz.
have hZ : norm_class_all_orders hNX GS (U : set XT) (zeta : X -> R^o).
  move=> k; apply: (norm_class_open_restriction (A := setT)) => //.
    exact: hU.
  exact: hsys_omega_radial_all_orders ha homega hc k.
have hDz : is_norm_class_one_field NX NS (U : set XT) zeta Dzeta.
  apply: (norm_class_one_field_open_restriction (A := setT)) => //.
    exact: hU.
  exact: hsys_omega_radial_class_one ha homega hd hc.
split.
  apply: (gt_7_5_vector_cutoff_product hp hmass0 hmass hK hKU hZ hDz hK0
    hsys_compose_sobolev).
  by move=> x i j _; rewrite /hsys_sphere_psi_differential
    gt_7_5_cutoff_product_differentialE.
have [M hM] := homegaB.
exists (M * hsys_C1c_norm g Dg).
rewrite /measure_almost_everywhere_on.
have -> : (U : set T) `\` [set x : T | NZ (zeta x *: g (u x)) <=
    M * hsys_C1c_norm g Dg] = set0.
  apply/seteqP; split=> // x [_ hx]; apply: hx.
  rewrite /= inner_normZ; apply: ler_pM => //.
  - exact: inner_norm_nonnegative.
  - exact: (hsys_C1c_sup_bound hg (u x)).
exact: measure_empty (euclidean_lebesgue_is_measure R n).
Qed.

End TestFunction.
