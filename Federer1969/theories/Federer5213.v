(** Federer (1969), 5.2.13, p. 551: if 0 < c, 0 < delta < 1 and m > 1,
    then there is a number gamma, depending only on m, n = m + k, c, M
    and delta, with the property [federer_5_2_13_property]. The proof
    follows p. 551: kappa bounds D E, D D E and D D D E on S^(m-1)
    uniformly in Y (5.2.13, first lines); for Omega with compact support
    and h_delta(Omega) < oo the convolution F = Omega * DE of 5.2.11,
    p. 549, is of class 1 with h_delta(DF) <= gamma_0 h_delta(Omega) by
    5.2.8(5), and c |DF| <= |Omega| by 5.2.11, p. 550; 5.2.12 and
    [federer_5_2_13_of_solution_operator] then give gamma = 9 gamma_0.
    The weak equation
      int <D(Omega * DE)(x) . D theta(x), Y> dL^m x = (Omega, D theta)
    of 5.2.11, p. 549, is assumed in [federer_5_2_11_weak_equation]. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerMetric
  InnerNormInequalities GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormOpenDomainLaws NormPartialDerivative CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm MeasureUP PartialFunctionUP
  PartialFunctionBasic EuclideanLebesgueDimensions EuclideanBallVolume
  RealPower HolderConstant HolderConstantCalculus EllipticL2
  EllipticSystemForms SphereIntegralParametric EssentialHomogeneityUP
  FrozenSystemStatements GradientKernelColumn GradientKernelConvolution
  EllipticGradientColumns EllipticWeakWholeGradient Federer5213Assembly.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Federer5213.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).
Local Notation vb := (@coordinate_basis R k).

(** Source for [federer_5_2_11_weak_equation]: Federer 5.2.11,
    p. 549: if Omega : R^m -> Hom(R^m, R^(n-m)) satisfies a Hölder
    condition and has compact support, then
      int <D(Omega * DE)(x) . D theta(x), Y> dL^m x = (Omega, D theta)
    for all theta in D(R^m, R^(n-m)), where E is the elementary solution
    associated with Y and Omega * DE = sum_i (e_i _| Omega) * D_i E. *)
Definition federer_5_2_11_weak_equation (c : R) :=
  forall (Up : S_m H R^o 2) (Om : X -> H) (delta : R) (F : X -> Y),
    is_strong_ellipticity_bound Up c -> 0 < delta ->
    (holder_constant setT (Om : T -> TH) delta < +oo)%E ->
    (exists r : R, forall x, r < NX x -> Om x = 0) ->
    is_gradient_kernel_convolution (elliptic_gradient_kernel Up) Om F ->
    norm_class GX GY setT F 1%N ->
    forall theta : X -> Y, is_elliptic_system_test setT theta ->
      exists a : R,
        is_elliptic_energy setT (fun _ => Up) (D setT F) (D setT theta) a /\
        elliptic_l2_pairing mu Q (Ht Om) (Ht (D setT theta)) a%:E.

(** Source for [federer_5_2_13]: Federer 5.2.13, p. 551: if 0 < c,
    0 < delta < 1 and m > 1, then there exists gamma such that for
    every strongly elliptic Y with ellipticity bound c and ||Y|| <= M,
    b in R^m, 0 < rho < oo and eta : B(b, rho) -> Hom(R^m, R^(n-m))
    with h_delta(eta) < oo there is F : R^m -> R^(n-m) of class 1 with
      h_delta(DF) <= gamma h_delta(eta),
      |DF| <= 2^(m+1) c^(-1) |eta|_{b,rho},
      int_{U(b,rho)} <DF(x) . D theta(x), Y> dL^m x = (eta, D theta)_{b,rho}
    for theta in D(U(b,rho), R^(n-m)); the weak equation of 5.2.11,
    p. 549, is the hypothesis [federer_5_2_11_weak_equation]. *)
Theorem federer_5_2_13 (c M delta : R) :
  (1 < m)%N -> 0 < c -> 0 < delta < 1 -> federer_5_2_11_weak_equation c ->
  exists gamma : R, @federer_5_2_13_property R m k c M delta gamma.
Proof.
move=> hm hc hDelta hW.
have hm0 : (0 < m)%N by apply: ltn_trans hm.
have [hd0 hd1] := andP hDelta.
have [kappa [hk hK]] :=
  @federer_5_2_13_solution_partials_bound R m k c M 3 hc.
pose gamma0 := ((m * k) ^ 2)%:R * gradient_column_constant m kappa delta.
have hg0 : 0 <= gamma0.
  apply: mulr_ge0=> //; rewrite /gradient_column_constant.
  have hs : 0 <= kappa * (m%:R * euclidean_unit_ball_volume R m).
    apply: mulr_ge0 (ltW hk) (mulr_ge0 (ler0n _ _) _).
    exact: ltW (euclidean_unit_ball_volumeE R m).2.
  have h1 : 0 <= 1 + delta^-1 by rewrite addr_ge0 // invr_ge0 ltW.
  have h2 : 0 <= (1 - delta)^-1 by rewrite invr_ge0 subr_ge0 ltW.
  apply: mulr_ge0; first by rewrite mulr_ge0 ?ler0n.
  by apply: addr_ge0=> //; apply: addr_ge0; apply: mulr_ge0.
exists (9 * gamma0).
apply: federer_5_2_13_of_solution_operator=> //; first exact: ltW.
move=> Up Om hUp hUpM hOmH [r0 hr0].
pose r := Num.max r0 0.
have hr : 0 <= r by rewrite le_max lexx orbT.
have hOff x : r < NX x -> Om x = 0.
  by move=> hx; apply: hr0; apply: le_lt_trans hx; rewrite le_max lexx.
have [hb hbE] := holder_constant_finite_value hOmH.
set beta := fine _ in hb hbE.
have hHolder x y : NH (Om x - Om y) <= beta * real_power (NX (x - y)) delta.
  by have := hb.2 x y Logic.I Logic.I; rewrite !inner_metric_distanceE.
pose Kc i l := elliptic_gradient_column Up l [:: i].
pose Kci i l j := elliptic_gradient_column Up l [:: j; i].
pose Kcii i l j j' := elliptic_gradient_column Up l [:: j'; j; i].
have hB (s : seq 'I_m) l u : (size s <= 3)%N -> NX u = 1 ->
    NY (elliptic_gradient_column Up l s u) <= kappa.
  move=> hs hu; have := hK Up (vb l) s u hUp hUpM hs hu.
  by rewrite coordinate_basis_inner_norm mulr1.
have [F [hconv [hF1 [hFH [C hC]]]]] :=
  @gradient_kernel_convolution_estimates R m k Kc Kci Kcii kappa hm0 hk
    (fun i l => elliptic_gradient_column_smooth l [:: i] hUp)
    (fun i l => elliptic_gradient_column_homogeneous l i hUp hm)
    (fun i l j w hw => elliptic_gradient_column_partial l [:: i] j hUp hw)
    (fun i l j j' w hw =>
      elliptic_gradient_column_partial l [:: j; i] j' hUp hw)
    (fun i l u => hB [:: i] l u isT)
    (fun i l j u => hB [:: j; i] l u isT)
    (fun i l j j' u => hB [:: j'; j; i] l u isT)
    Om beta r delta hDelta hb.1 hr hHolder hOff.
have hWF := hW Up Om delta F hUp hd0 hOmH (ex_intro _ r0 hr0) hconv hF1.
exists F; split; first exact: hF1.
split.
  rewrite hbE -EFinM; apply: holder_constant_least_finite.
  split; first exact: mulr_ge0 hg0 hb.1.
  move=> x y _ _; rewrite !inner_metric_distanceE.
  exact: hFH x y.
split=> //.
have hInt (x : X) : setT x -> norm_domain_interior NX setT x.
  by move=> _; exact: norm_full_domain_interior.
have hOm0 : norm_class_zero NX NH setT Om.
  exact: (holder_constant_class_zero (hB := hH) (hC := hX) hInt hd0 hOmH).
have hr2 : 0 <= 2 * (r + 1) by apply: mulr_ge0=> //; apply: addr_ge0.
exact: (elliptic_weak_whole_gradient_bound hm0 hUp hUpM hF1 hOm0
  (ex_intro _ r0 hr0) hr2 hC hWF).
Qed.

End Federer5213.
