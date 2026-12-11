(** Federer (1969), 3.1.23, pp. 236–237, and 4.2.26, p. 432.
    The balanced lift of a modular class has ordinary boundary
    avoidance wherever its support is locally on the submanifold
    and its modular boundary is absent. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology lra ring.
From Federer Require Import Hom HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  AffineSubspaceSpace NormDiffeomorphismUP EuclideanSubmanifoldUP
  SubmanifoldTangentPlane TangentConeUP SupportedStraighteningUP
  SubmanifoldSupportedStraightening CurrentSpaces CurrentBoundary
  FlatCurrentsUP IntegralCurrentInclusions IntegralCurrentUnionInclusions
  FlatChainsModNuCongruence CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzPushforwardBoundary
  CurrentFlatSupportSectionRecovery LipschitzUP LipschitzBasic
  NuRepresentativeDefinition NuRepresentativeFlatteningTolerance
  NuSubmanifoldRepresentativePush NuSubmanifoldModularSupportImage
  NuSubmanifoldFlattenedBoundary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldCurvedBoundary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j nu : nat.
Local Notation m := j.+1.
Local Notation X d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Local Notation F d := (@setT (X d)).
Local Notation hF d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (NX d) x).
Local Notation C d := (@current_space R h2 d (F d) (hF d) m).
Local Notation Bal d := (@nu_representative R h2 d (F d) (hF d) nu m).
Local Notation bd d := (@current_boundary R h2 d j (F d) (hF d)).
Local Notation spt d p := (@current_support R h2 d (F d) (hF d) p).
Local Notation sptNu d := (@nu_support R h2 d (F d) (hF d) nu j).
Local Notation Img := (fun (_ : X n) (_ : True) => (Logic.I : True)).
Local Notation Push p f hf := (@CurrentFlatLipschitzPushforward.value R h2
  n n p (F n) (F n) (hF n) (hF n) f Img hf).
Local Notation NXn := (NX n).
Local Notation Lip f L :=
  (@is_metric_lipschitz_bound R (XT n) (XT n) (F n) f L).
Hypothesis hTop : forall (P : C m) (x : X m),
  Bal m P -> ~ sptNu m (bd m P) x -> ~ spt m j (bd m P) x.

(** Source for [nu_submanifold_curved_boundary_avoidance]:
    The straightening theorem 3.1.23 can be used with distortion
    small enough to preserve the representative bound from p. 430.
    Transport the affine boundary absence back by its inverse. *)
Theorem nu_submanifold_curved_boundary_avoidance (T : C n) (B : set (X n))
    (b : X n) (r : R) :
  (0 < nu)%N -> Bal n T -> @is_euclidean_submanifold R n m 1%N B ->
  B b -> 0 < r -> (forall x, NXn (x - b) <= r -> spt n m T x -> B x) ->
  ~ sptNu n (bd n T) b -> ~ spt n j (bd n T) b.
Proof.
move=> hNu hTB hB hb hr hSup hNo.
have [e [he hE1 hGap _]] := @nu_flattening_tolerance R m nu 1 0
  (lexx 0) ltr01.
pose L := 1 + e.
have hL : 0 < L by rewrite /L; lra.
have hL1 : 1 < L by rewrite /L; lra.
pose t := L^-1.
have ht : (0 < t < 1).
  apply/andP; split; first by rewrite /t invr_gt0.
  by rewrite /t (invf_lt1 hL).
have [rho [hRho hData]] := @federer_3_1_23 R n m 1%N B b t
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
  (X n) (X n) NXn NXn (hNX n) (hNX n) (F n) (F n) f g 1%N hDiff x I.
have hfg y : f (g y) = y := @norm_diffeomorphism_right_inverse R
  (X n) (X n) NXn NXn (hNX n) (hNX n) (F n) (F n) f g 1%N hDiff y I.
have hFL : Lip f L.
  split; first exact: ltW hL.
  move=> x y _ _; rewrite !real_norm_metric_distanceE.
  by have := controlled_straightening_forward_lipschitz hD x y;
    rewrite /t invrK.
have hGL : Lip g L.
  split; first exact: ltW hL.
  move=> x y _ _; rewrite !real_norm_metric_distanceE.
  by have := controlled_straightening_inverse_lipschitz hD x y;
    rewrite /t invrK.
pose hf := metric_lipschitz_is_local (metric_lipschitz_of_bound hFL).
pose hg := metric_lipschitz_is_local (metric_lipschitz_of_bound hGL).
have hTI := rectifiable_current_is_integral_flat hTB.1.
have hTF := integral_flat_current_is_flat hTI.
pose P := Push m f hf T hTF.
have hPB := @nu_submanifold_balanced_push R h2 n nu m (hF n)
  f g hf T hTF L hNu hTB hL hGap hgf hfg hFL hGL.
pose hPF := (@CurrentFlatLipschitzPushforward.laws R h2 n n m
  (F n) (F n) (hF n) (hF n) f Img hf T hTF).1.
have [Z eA] := @submanifold_tangent_plane R n m 1%N B b (leqnn 1%N) hB hb.
pose A := affine_coset b Z.
have hA : @is_affine_subspace_dim R (X n) m A by exists b, Z.
have hFa : A (f b).
  have h0 : NXn (b - b) < t * c.
    by rewrite subrr inner_norm0 mulr_gt0 ?hc ?invr_gt0.
  rewrite /A /affine_coset /= -eA.
  exact ((controlled_straightening_local_plane hD (x:=b) h0).1 hb).
pose s := (t * c) / (2 * L).
have hTC : 0 < t * c := mulr_gt0 (andP ht).1 hc.
have h2L : 0 < 2 * L by rewrite mulr_gt0 ?ltr0n ?hL.
have hs : 0 < s := divr_gt0 hTC h2L.
have hS : L * s = (t * c) / 2.
  have hE : s * (2 * L) = t * c by rewrite /s divfK ?gt_eqF.
  have hE' : ((t * c) / 2) * 2 = t * c by rewrite divfK ?gt_eqF ?ltr0n.
  apply: (mulIf (lt0r_neq0 h2L)).
  transitivity (L * (s * (2 * L))); first by ring.
  transitivity (((t * c) / 2) * 2 * L); last by ring.
  by rewrite hE hE' mulrC.
have hSmall : (t * c) / 2 < t * c by lra.
have hLarge : t * c <= c.
  have h := ler_wpM2r (ltW hc) (ltW (andP ht).2).
  by rewrite mul1r in h.
have hPlane y : NXn (y - f b) <= s -> spt n m P y -> A y.
  move=> hy hY.
  have [x hx ex] := @current_flat_lipschitz_pushforward_support R h2 n n m
    (F n) (F n) (hF n) (hF n) f Img hf T hTF y hY.
  have hG := hGL.2 (f x) (f b) I I.
  rewrite !real_norm_metric_distanceE !hgf ex in hG.
  have hX := le_trans hG (ler_wpM2l (ltW hL) hy).
  rewrite hS in hX.
  have hXc := le_lt_trans hX hSmall.
  have hXr := ltW (lt_trans (lt_le_trans hXc hLarge) hcr).
  rewrite -ex /A /affine_coset /= -eA.
  exact ((controlled_straightening_local_plane hD (x:=x) hXc).1
    (@hSup x hXr hx)).
have hBTI := nu_global_boundary_integral_flat hTI.
have hBPI := nu_global_boundary_integral_flat
  (rectifiable_current_is_integral_flat hPB.1).
have hBTF := integral_flat_current_is_flat hBTI.
have hBPF := integral_flat_current_is_flat hBPI.
have eB := @current_flat_lipschitz_pushforward_boundary R h2 n n j
  (F n) (F n) (hF n) (hF n) f Img hf T hTF hBTF.
have hPNo : ~ sptNu n (bd n P) (f b).
  rewrite eB => hBad.
  have [x hx ex] := @nu_submanifold_modular_support_image R h2 nu j n n
    f hf (bd n T) hBTF hBTI (f b) hBad.
  have eX : x = b := can_inj hgf ex.
  by apply: hNo; rewrite -eX.
have hPJ := @nu_submanifold_cut_boundary_avoidance R h2 n j nu hTop
  P (f b) s A hPB hs hFa hA hPlane hPNo.
have eT : Push m g hg P hPF = T :=
  @current_flat_support_section_recovery R h2 n n m
    (F n) (F n) (hF n) (hF n) f g Img Img hf hg T hTF (fun x _ => hgf x).
have eBP := @current_flat_lipschitz_pushforward_boundary R h2 n n j
  (F n) (F n) (hF n) (hF n) g Img hg P hPF hBPF.
rewrite -eT eBP => hBad.
have [y hy ey] := @current_flat_lipschitz_pushforward_support R h2 n n j
  (F n) (F n) (hF n) (hF n) g Img hg (bd n P) hBPF b hBad.
by apply: hPJ; rewrite -ey hfg.
Qed.
End NuSubmanifoldCurvedBoundary.
