(** Federer (1969), 3.1.23, pp. 236–237, and 4.2.26, p. 432.
    A modular class supported locally on a C^1 submanifold
    of its degree has a rectifiable representative there. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness AffineSubspaceSpace NormDiffeomorphismUP
  EuclideanSubmanifoldUP SubmanifoldTangentPlane TangentConeUP
  SupportedStraighteningUP SubmanifoldSupportedStraightening
  CurrentSpaces FlatCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentUnionInclusions
  RectifiableCurrentPushforward CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed CurrentFlatSupportSectionRecovery
  LipschitzUP LipschitzBasic FlatChainsModNuCongruence
  FlatChainsModNuSplit FlatChainsModNuPushforward NuBoundaryChartPush
  NuSubmanifoldAffineModularGerm NuSubmanifoldModularSupportImage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldChartRectifiableGerm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation GIF := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation sptNu := (@nu_support R h2 n Full hFull nu m).
Local Notation img := (fun (_ : X) (_ : True) => (Logic.I : True)).
Local Notation Push f hf := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  Full Full hFull hFull f img hf).
Local Notation Lip f L := (@is_metric_lipschitz_bound R XT XT Full f L).

(** Source for [nu_submanifold_chart_rectifiable_germ]: flatten
    the support using 3.1.23, apply affine rectifiability in
    the chart, and transport the rectifiable germ back as in
    the 4.1.31(2) argument extended on p. 432. *)
Theorem nu_submanifold_chart_rectifiable_germ (T : C) (B : set X)
    (b : X) (r : R) :
  GIF T -> @is_euclidean_submanifold R n m 1%N B -> B b -> 0 < r ->
  (forall x, NX (x - b) <= r -> sptNu T x -> B x) ->
  exists S : C, Rect S /\ ~ sptNu (T - S) b.
Proof.
move=> hTI hB hb hr hSup.
have ht : (0 < (1/2 : R) < 1) by apply/andP; split; lra.
have [rho [hRho hData]] := @federer_3_1_23 R n m 1%N B b (1/2)
  (leqnn 1%N) hB hb ht.
pose c := Num.min r rho / 2.
have hc : 0 < c by rewrite /c divr_gt0 ?ltr0n ?lt_min ?hr ?hRho.
have [hcr hcRho] : c < r /\ c < rho.
  have h1 : Num.min r rho <= r by rewrite ge_min lexx ?orbT.
  have h2' : Num.min r rho <= rho by rewrite ge_min lexx ?orbT.
  by split; rewrite /c; lra.
have [f [g hD]] := hData c hc hcRho.
have hDiff := controlled_straightening_diffeomorphism hD.
have hgf x : g (f x) = x := @norm_diffeomorphism_left_inverse R
  X X NX NX hNX hNX Full Full f g 1%N hDiff x I.
have hfg y : f (g y) = y := @norm_diffeomorphism_right_inverse R
  X X NX NX hNX hNX Full Full f g 1%N hDiff y I.
have hFL : Lip f 2.
  split; first exact: ler0n.
  move=> x y _ _; rewrite !real_norm_metric_distanceE.
  by have := controlled_straightening_forward_lipschitz hD x y;
    rewrite div1r invrK.
have hGL : Lip g 2.
  split; first exact: ler0n.
  move=> x y _ _; rewrite !real_norm_metric_distanceE.
  by have := controlled_straightening_inverse_lipschitz hD x y;
    rewrite div1r invrK.
pose hf := metric_lipschitz_is_local (metric_lipschitz_of_bound hFL).
pose hg := metric_lipschitz_is_local (metric_lipschitz_of_bound hGL).
have hTF := integral_flat_current_is_flat hTI.
pose P := Push f hf T hTF.
pose hPF := (@CurrentFlatLipschitzPushforward.laws R h2 n n m Full Full
  hFull hFull f img hf T hTF).1.
have hPI := @nu_boundary_chart_push_integral_flat R h2 n n f hf m T hTF hTI.
have ePF := @nu_submanifold_modular_support_section R h2 nu m n n
  f g hf hg T hTF hTI (fun x _ => hgf x).
have [L eA] := @submanifold_tangent_plane R n m 1%N B b (leqnn 1%N) hB hb.
pose A := affine_coset b L.
have hA : @is_affine_subspace_dim R X m A by exists b, L.
pose s := c / 8.
have hs : 0 < s by rewrite /s divr_gt0 ?ltr0n.
have hPPlane y : NX (y - f b) <= s -> sptNu P y -> A y.
  move=> hy hY; rewrite ePF in hY.
  have [x hx ex] := hY.
  have hy' : NX (f x - f b) <= s by rewrite ex.
  have hG := hGL.2 (f x) (f b) I I.
  rewrite !real_norm_metric_distanceE !hgf in hG.
  have hxr : NX (x - b) <= r by rewrite /s in hy'; lra.
  have hxc : NX (x - b) < (1/2) * c by rewrite /s in hy'; lra.
  rewrite -ex /A /affine_coset /= -eA.
  exact ((controlled_straightening_local_plane hD (x:=x) hxc).1
    (@hSup x hxr hx)).
have [Y [hYR hNo]] := @nu_submanifold_affine_modular_germ R h2 n nu m
  P (f b) s A hPI hs hA hPPlane.
have hYI := rectifiable_current_is_integral_flat hYR.
have hYF := integral_flat_current_is_flat hYI.
pose S := Push g hg Y hYF.
have hSR : Rect S.
  have [K hK] := hYR.
  exists (@current_lipschitz_compact_image R n n Full Full hFull g img hg K).
  exact: rectifiable_current_lipschitz_pushforward hK.
have hDI := nu_gif_sub hPI hYI.
have hDF := integral_flat_current_is_flat hDI.
have eT : Push g hg P hPF = T :=
  @current_flat_support_section_recovery R h2 n n m Full Full hFull hFull
    f g img img hf hg T hTF (fun x _ => hgf x).
have eD : Push g hg (P - Y) hDF = T - S.
  rewrite (@nu_flat_push_sub R h2 n n Full Full hFull hFull g img hg
    m P Y hPF hYF hDF) eT.
  by [].
exists S; split; first exact hSR.
rewrite -eD => hb0.
have [y hy e] := @nu_submanifold_modular_support_image R h2 nu m n n
  g hg (P - Y) hDF hDI b hb0.
have ey : y = f b by rewrite -e hfg.
by apply: hNo; rewrite -ey.
Qed.
End NuSubmanifoldChartRectifiableGerm.
