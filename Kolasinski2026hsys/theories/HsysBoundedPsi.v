(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 4.7 (thm:bounded), lines 1137–1141 of the manuscript: for
    0 < R_1 < ∞ choose γ : R -> R of class ∞ with γ(t) = 0 for t <= R_1
    and γ(t) = 1 for t >= R_1 + 1, and define ψ : R^{n+1} -> R^{n+1} by
    ψ(y) = γ(|y|) y. Then ψ is of class ∞, Dψ is bounded, Dψ(y) = 0 for
    |y| <= R_1, and ψ(y) = y for |y| >= R_1 + 1.

    Here γ = 1 - γ_0, where γ_0 is the function of [hsys_cutoff_all_orders]
    (HsysCutoff.v, HsysRadialCutoff.v) for t = R_1, s = R_1 + 1; thus
    γ(τ) = 0 for τ <= R_1 and γ(τ) = 1 for τ >= R_1 + 3/4. The map ψ is
    treated through its components ψ_j(y) = γ(|y|) y_j, which are the
    maps used in the vector form of Gilbarg and Trudinger, Lemma 7.5
    ([gt_7_5_vector_chain_rule_lp]). The function y |-> γ(|y|) is the
    radial profile of HsysRadialCutoff.v with a = 0; class ∞ is Federer
    3.1.11, p. 220, the product rule is Federer 3.1.11, pp. 220–222
    ([norm_differential_scalar_product], [norm_class_scalar_product]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities
  HilbertFormCompactness InnerNormDifferential NormDifferentialUP
  NormDifferentialLinear NormDifferentialScalarProduct NormClassOneUP
  NormClassHigherUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormHigherCurveDerivativeUP RealCurveDerivativeUP
  RealCurveDerivativeLaws NormOpenDomainLaws DifferentialGradientUP
  CoordinateProjection EuclideanCoordinateMetric NormDifferentialDirectional.
From Kolasinski2026 Require Import HsysRadialCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BoundedPsi.
Variables (R : realType) (d : nat).
Local Notation Y := (R_n R d).
Local Notation hY := (@euclidean_inner_productP R d).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation dotY := (@euclidean_inner_product R d).
Local Notation ey := (@coordinate_basis R d).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).

(** Source for [hsys_coordinate_hom]: the j-th coordinate function
    y |-> y_j of R^d, a member of Hom(R^d, R) (Federer 1.1.1, 1.4.5).
    Supporting definition. *)
Definition hsys_coordinate_hom (j : 'I_d) : Hom Y R^o.
Proof.
apply: (@HomMap R Y R^o (fun y : Y => (y j : R^o))).
by apply/asboolP => c x y; rewrite !ffunE.
Defined.

(** Source for [hsys_coordinate_homE]: the value y_j of the j-th
    coordinate function. *)
Lemma hsys_coordinate_homE (j : 'I_d) (y : Y) : hsys_coordinate_hom j y = y j.
Proof. by []. Qed.

(** Source for [hsys_coordinate_bounded]: |y_j| <= |y|, Federer 1.7.1,
    p. 28 ([euclidean_coordinate_norm_bound]); hence the coordinate
    function is a bounded linear map (Federer 3.1.1, p. 209). *)
Lemma hsys_coordinate_bounded (j : 'I_d) :
  norm_bounded_linear NY NS (hsys_coordinate_hom j).
Proof.
exists 1; split=> // y; rewrite mul1r hsys_coordinate_homE.
exact: euclidean_coordinate_norm_bound.
Qed.

(** Source for [hsys_constant_curve_derivative]: a constant function
    has the derivative 0 (Federer 2.9.19, p. 163). Supporting lemma. *)
Lemma hsys_constant_curve_derivative (c x : R) :
  has_real_curve_derivative (fun _ : R => c) x 0.
Proof.
apply: (@punctured_real_limit_congr R (fun _ => 0)); last first.
  exact: punctured_real_constant_limit.
by move=> h _; rewrite subrr mul0r.
Qed.

(** Source for [hsys_4_7_psi]: Kolasiński (2026), proof of 4.7, lines
    1137–1141: for 0 < R_1 there is γ : R -> R of class ∞ with
    γ(t) = 0 for t <= R_1 and γ(t) = 1 for t >= R_1 + 1, such that the
    components ψ_j(y) = γ(|y|) y_j of ψ(y) = γ(|y|) y are of class ∞, with
    differential fields Dψ_j of class 1 satisfying
    |Dψ_j(y)(e_i)| <= 1 + 2 (R_1 + 1) (Dψ is bounded) and Dψ_j(y) = 0 for
    |y| <= R_1. That ψ(y) = y for |y| >= R_1 + 1 is immediate from
    γ(t) = 1 for t >= R_1 + 1. *)
Theorem hsys_4_7_psi (R1 : R) : 0 < R1 ->
  exists (gamma : R -> R) (Dpsi : 'I_d -> Y -> Hom Y R^o),
  [/\ norm_class_all_orders GS GS (fun _ => True) (gamma : R^o -> R^o),
    (forall t, t <= R1 -> gamma t = 0) /\
      (forall t, R1 + 1 <= t -> gamma t = 1),
    forall j, norm_class_all_orders hNY GS setT
      (fun y : Y => (gamma (NY y) * y j : R^o)),
    forall j, is_norm_class_one_field NY NS setT
      (fun y : Y => gamma (NY y) * y j) (Dpsi j) &
    (forall j y i, `|Dpsi j y (ey i)| <= 1 + 2 * (R1 + 1)) /\
      (forall j y, NY y <= R1 -> Dpsi j y = 0)].
Proof.
move=> hR1.
have hts : R1 < R1 + 1 by lra.
have [g0 [dg0 [hgs hgd hgb [hgl hgr] hgs']]] := hsys_cutoff_all_orders hts.
pose gamma := fun x : R => 1 - g0 x.
pose dgamma := fun x : R => 0 - dg0 x.
have hgam : norm_class_all_orders GS GS (fun _ => True) (gamma : R^o -> R^o).
  move=> k; apply: (norm_class_subtract _ (hgs k)).
  exact: (@norm_class_constant R R^o R^o NS NS GS GS (fun _ => True)
    (1 : R^o) k (fun x _ => norm_full_domain_interior NS x)).
have hgamd x : has_real_curve_derivative gamma x (dgamma x).
  exact: (has_real_curve_derivative_subtract
    (hsys_constant_curve_derivative 1 x) (hgd x)).
have hgamc x : x <= R1 -> gamma x = 0 by move=> hx; rewrite /gamma hgl ?subrr.
have hgam1 x : R1 + 3 * (R1 + 1 - R1) / 4 <= x -> gamma x = 1.
  by move=> hx; rewrite /gamma hgr ?subr0.
(* The derivative of γ vanishes off (R_1, R_1 + 3/4). *)
have hdg0 x : ~ (R1 < x < R1 + 3 * (R1 + 1 - R1) / 4) -> dgamma x = 0.
  move=> hx; rewrite /dgamma.
  suff -> : dg0 x = 0 by rewrite subr0.
  have [hle|hgt] := leP x R1.
    apply: (hsys_derivative_max_zero (hgd _)) => z.
    by rewrite (hgl _ hle); case/andP: (hgb z).
  have hs : R1 + 3 * (R1 + 1 - R1) / 4 <= x.
    by rewrite leNgt; apply/negP => hlt; apply: hx; rewrite hgt hlt.
  apply: (hsys_derivative_min_zero (hgd _)) => z.
  by rewrite (hgr x hs); case/andP: (hgb z).
have hdgb x : `|dgamma x| <= 2.
  have /andP[h1 h2] := hgs' x.
  rewrite /dgamma sub0r ger0_norm //.
  by move: h2; rewrite addrAC subrr add0r invr1 mulr1.
pose phi := hsys_radial gamma (0 : Y).
pose Dphi := hsys_radial_differential dgamma (0 : Y).
pose gphi := hsys_radial_gradient dgamma (0 : Y).
have ephi (y : Y) : phi y = gamma (NY y) by rewrite /phi /hsys_radial subr0.
have hphi := hsys_radial_all_orders (0 : Y) hR1 hgam hgamc.
have hDphi := hsys_radial_differentialP (0 : Y) hR1 hgamd hgamc.
pose Dpsi := fun (j : 'I_d) (y : Y) => scalar_vector_product_linear_term
  (phi y) (hsys_coordinate_hom j y) (Dphi y) (hsys_coordinate_hom j).
have eDpsi j y (w : Y) : Dpsi j y w = Dphi y w * y j + phi y * w j.
  by rewrite /Dpsi /scalar_vector_product_linear_term hom_addE hom_compE.
have efun j : (fun y : Y => (gamma (NY y) * y j : R^o)) =
    (fun y : Y => phi y *: (hsys_coordinate_hom j y : R^o)).
  by apply: funext => y; rewrite ephi.
have hclass j : norm_class_all_orders hNY GS setT
    (fun y : Y => (gamma (NY y) * y j : R^o)).
  move=> k; rewrite efun; apply: (norm_class_scalar_product (hphi k)).
  exact: (norm_class_linear hNY GS k
    (fun x _ => norm_full_domain_interior NY x) (hsys_coordinate_bounded j)).
(* |grad φ(y)| |y| <= 2 (R_1 + 1). *)
have hgy (y : Y) : NY (gphi y) * NY y <= 2 * (R1 + 1).
  rewrite /gphi hsys_radial_gradient_norm subr0.
  case: eqP => [_|_]; first by rewrite mul0r; lra.
  have [hlt|hge] := ltP (NY y) (R1 + 1).
    apply: ler_pM => //; first exact: inner_norm_nonnegative.
    exact: ltW.
  by rewrite hdg0 ?normr0 ?mul0r; lra.
exists gamma, Dpsi; split=> //.
- split=> // t ht; apply: hgam1; lra.
- move=> j; have [D0 hD0] := (norm_class_firstP hNY GS setT _).1 (hclass j 1%N).
  suff -> : Dpsi j = D0 by [].
  apply: funext => y; apply: (norm_differential_unique hNY GS _
    (norm_class_one_differential hD0 (Logic.I : setT y))).
  rewrite efun; apply: (norm_differential_scalar_product hNY GS (hDphi y)).
  exact: (@norm_differential_linear R Y R^o NY NS hNY GS setT y
    (hsys_coordinate_hom j) (norm_full_domain_interior NY y)
    (hsys_coordinate_bounded j)).
split.
  move=> j y i; rewrite eDpsi.
  have h1 : `|phi y * ey i j| <= 1.
    rewrite normrM; apply: (@le_trans _ _ (1 * 1)); last by rewrite mulr1.
    apply: ler_pM => //.
      rewrite ephi /gamma; have /andP[h1 h2] := hgb (NY y).
      by rewrite ger0_norm; lra.
    by rewrite ffunE; case: eqP; rewrite ?normr1 ?normr0.
  have h2 : `|Dphi y (ey i) * y j| <= 2 * (R1 + 1).
    rewrite normrM; apply: le_trans (hgy y); apply: ler_pM => //.
      apply: le_trans (hsys_radial_differential_le dgamma 0 y (ey i)) _.
      by rewrite euclidean_coordinate_unit_norm mulr1.
    exact: euclidean_coordinate_norm_bound.
  apply: le_trans (ler_normD _ _) _; rewrite addrC; exact: lerD h1 h2.
move=> j y hy; apply: hom_ext => w; rewrite eDpsi hom_zeroE.
have -> : phi y = 0 by rewrite ephi hgamc.
suff -> : Dphi y w = 0 by rewrite mul0r mul0r addr0.
rewrite /Dphi /hsys_radial_differential hom_scaleE subr0 hdg0 ?scale0r //.
by case/andP => h _; lra.
Qed.

End BoundedPsi.
