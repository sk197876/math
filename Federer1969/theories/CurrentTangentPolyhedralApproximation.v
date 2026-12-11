(** Federer (1969), 4.3.17, pp. 457–458. The approximation
    in mass on the original coordinates uses the inverse
    diffeomorphism of 4.2.20, p. 417, after the mass density
    of integral currents in 4.1.24, p. 380. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness NormDiffeomorphismUP LipschitzUP LipschitzBasic
  SmoothCompactSet
  CurrentSpaces CurrentMassSealed CurrentSliceFlatLength
  CurrentMassFiniteAlgebra
  CurrentVariationSubadditive ScalarRectangleBoxDensity FlatCurrentsUP
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentUnionGroups
  IntegralCurrentUnionInclusions RectifiableImageIntegral
  RectifiableCurrentBasic RectifiableCurrentPushforward
  CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed CurrentFlatSupportSectionRecovery
  FlatChainsModNuSplit FlatChainsModNuSlice FlatChainsModNuPushforward
  TopologicalGroupUP
  IntegralApproximationStatement IntegralApproximationTheorem
  PolyhedralCurrentUnion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentPolyhedralApproximation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation Flat := (@is_flat_current R h2 n m Full hFull).
Local Notation PolyInt := (@is_integral_polyhedral_current R h2 n m Full hFull).
Local Notation Loc f := (@is_locally_metric_lipschitz R XT XT Full f).
Local Notation Lip f L := (@is_metric_lipschitz_bound R XT XT Full f L).
Local Notation hImg := (fun (_ : X) (_ : True) => (Logic.I : True)).
Local Notation Push f hf := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  Full Full hFull hFull f hImg hf).

(** Source for [current_tangent_polyhedral_image_mass_approximation]:
    the physical mass approximation by inverse images of integral
    polyhedral currents in 4.3.17, pp. 457–458. Keep the actual C^1
    diffeomorphism and flat-current image in the witness. *)
Theorem current_tangent_polyhedral_image_mass_approximation
    (T : C) (delta : R) : Rect T -> 0 < delta ->
  exists (P : C) (f g : X -> X) (hg : Loc g) (hPF : Flat P),
    PolyInt P /\ is_norm_diffeomorphism hNX hNX Full Full f g 1%N /\
    (forall x y, NX (f x - f y) <= 2 * NX (x-y) /\
      NX (g x - g y) <= 2 * NX (x-y)) /\
    (M (T - Push g hg P hPF) < delta%:E)%E.
Proof.
move=> [K hK] hDelta.
have hd2 : 0 < delta / 2 by rewrite divr_gt0 ?ltr0n.
have [A [hIK hTI]] := @integral_current_mass_dense_in_rectifiable
  R h2 n Full hFull K m T hK (delta / 2) hd2.
have hIi : @is_integral_current R h2 n Full hFull m A by exists K.
have hIR := integral_current_is_rectifiable hIi.
have hIF := (rectifiable_current_is_flat_finite_mass hIR).1.
pose c := (2 : R) ^+ m.
have hc : 0 < c by rewrite /c exprn_gt0 ?ltr0n.
pose eps := Num.min 1 (delta / (4 * c)).
have he : 0 < eps by rewrite /eps lt_min ltr01 divr_gt0 ?mulr_gt0 ?ltr0n.
have he1 : eps <= 1 by rewrite /eps ge_min lexx.
have heSmall : eps <= delta / (4 * c) by rewrite /eps ge_min lexx ?orbT.
have [P [f [g hD]]] := @federer_4_2_20 R h2 n m hFull A eps hIi he.
have hDiffeo := integral_approximation_diffeomorphism hD.
have hP := integral_approximation_polyhedral hD.
have hPR := integral_current_is_rectifiable
  (integral_polyhedral_current_is_integral hP).
have hPF := (rectifiable_current_is_flat_finite_mass hPR).1.
have hfL : Lip f (1 + eps).
  split; first by rewrite addr_ge0 ?ler01 ?ltW.
  move=> x y _ _; exact: integral_approximation_lipschitz hD x y.
have hgL : Lip g 2.
  split; first exact: ler0n.
  move=> x y _ _.
  apply: le_trans (integral_approximation_inverse_lipschitz hD x y) _.
  have h1 : 1 + eps <= 2 by lra.
  exact: (ler_wpM2r (inner_norm_nonnegative _ _) h1).
pose hf := metric_lipschitz_is_local (metric_lipschitz_of_bound hfL).
pose hg := metric_lipschitz_is_local (metric_lipschitz_of_bound hgL).
pose J := Push f hf A hIF.
pose hJF := (@CurrentFlatLipschitzPushforward.laws R h2 n n m
  Full Full hFull hFull f hImg hf A hIF).1.
have hJR : Rect J.
  exists (@current_lipschitz_compact_image R n n Full Full hFull f hImg hf K).
  exact: rectifiable_current_lipschitz_pushforward
    (integral_current_is_rectifiable_supported hIK).
pose D := J - P.
have [L hL] := @nu_flat_global_rect_sub R h2 n Full hFull m J P hJR hPR.
pose hDF : Flat D := ex_intro _ L
  (@rectifiable_current_flat_supported R h2 n m Full hFull L D hL).
have hBoundN := integral_approximation_normal_mass hD hImg hf hIF.
have hBound : (M D <= eps%:E)%E.
  rewrite /D -current_mass_negate opprB.
  exact: le_trans (current_mass_le_normal_mass _) hBoundN.
have hG : @is_metric_lipschitz_bound R XT XT
    (smooth_compact_carrier L) g 2.
  split; first exact hgL.1.
  by move=> x y _ _; exact: hgL.2 x y Logic.I Logic.I.
have hPush := @nu_flat_push_mass R h2 n n Full Full hFull hFull
  g hImg hg L m D hDF 2 hL hG.
have eJ : Push g hg J hJF = A.
  apply: (@current_flat_support_section_recovery R h2 n n m Full Full
    hFull hFull f g hImg hImg hf hg A hIF) => x _.
  exact: (@norm_diffeomorphism_left_inverse R X X NX NX hNX hNX Full Full
    f g 1 hDiffeo x Logic.I).
have eD : Push g hg D hDF = A - Push g hg P hPF.
  rewrite /D (@nu_flat_push_sub R h2 n n Full Full hFull hFull
    g hImg hg m J P hJF hPF hDF) eJ.
  by [].
rewrite eD in hPush.
have hErr : (M (A - Push g hg P hPF) <= (delta / 4)%:E)%E.
  apply: le_trans hPush _; rewrite -/c.
  have hc0 : (0 <= c%:E)%E by rewrite lee_fin; exact: ltW hc.
  apply: le_trans (lee_wpmul2l hc0 hBound) _.
  rewrite -EFinM lee_fin.
  have h4c : 0 < 4 * c by rewrite mulr_gt0 ?ltr0n.
  have hCe := ler_wpM2l (ltW hc) heSmall.
  have hFour : (4 : R) != 0 by rewrite pnatr_eq0.
  have hNorm : c * (delta / (4 * c)) = delta / 4.
    by field; rewrite ?(gt_eqF hc) ?(gt_eqF h4c) ?(negbTE hFour).
  by rewrite hNorm in hCe.
exists P, f, g, hg, hPF; split; first exact hP.
split; first exact hDiffeo.
split.
- move=> x y.
  split; last by have := hgL.2 x y Logic.I Logic.I;
    rewrite !real_norm_metric_distanceE.
  have h1 : 1 + eps <= 2 by lra.
  have hh := hfL.2 x y Logic.I Logic.I.
  move: hh; rewrite !real_norm_metric_distanceE=> hh.
  exact: le_trans hh (ler_wpM2r (real_seminorm_nonnegative hNX.1 _) h1).
have e : T - Push g hg P hPF = (T - A) + (A - Push g hg P hPF)
  by rewrite addrA subrK.
rewrite e; apply: le_lt_trans (current_mass_subadditive _ _) _.
apply: le_lt_trans (leeD (ltW hTI) hErr) _.
rewrite -EFinD lte_fin; lra.
Qed.
End CurrentTangentPolyhedralApproximation.
