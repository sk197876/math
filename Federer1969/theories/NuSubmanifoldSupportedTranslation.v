(** Federer (1969), 3.1.23, pp. 236–237, and 4.2.26, p. 432.
    A sufficiently small translation on the inner ball extends
    to a smooth diffeomorphism fixed off the outer ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra ring.
From Federer Require Import Hom TensorUP GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness FiniteCoordinates FiniteNormEquivalence
  NormDifferentialLinear NormDifferentialArithmetic NormClassOneUP
  NormDifferentialDirectional
  NormRegularity NormRegularityOperations NormRegularityLinearMaps
  NormDiffeomorphismUP NormHigherCurveDerivativeUP NormedPrimitiveCell
  ProductInnerDifferential AnnularCutoffUP AnnularCutoffSealed
  AnnularCutoffScaling ScaledCutoffUP EuclideanSupportedDiffeomorphism
  LipschitzUP LipschitzBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldSupportedTranslation.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation Lip f L := (@is_metric_lipschitz_bound R XT XT Full f L).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (@scalar_absolute_value_norm R).

(** Source for [nu_submanifold_supported_translation]: the
    small supported change of coordinates of 3.1.23 gives
    translations on a ball for the constancy on p. 432. The
    radius and the prescribed Lipschitz bound are positive. *)
Theorem nu_submanifold_supported_translation (a : X) (r e : R) :
  0 < r -> 0 < e -> e <= 1 ->
  exists delta : R, 0 < delta /\ forall v : X, NX v < delta ->
  exists f g : X -> X,
    norm_class_all_orders hNX hNX Full f /\
    is_norm_diffeomorphism hNX hNX Full Full f g 1%N /\
    (Lip f (1 + e) /\ Lip g (1 + e)) /\
    (forall x, NX (x - a) <= r / 2 -> f x = x + v) /\
    (forall x, r < NX (x - a) -> f x = x).
Proof.
move=> hr he he1.
pose c := e / 2.
have hc : 0 < c by rewrite /c divr_gt0 ?ltr0n.
have hc1 : c < 1 by rewrite /c ltr_pdivrMr ?ltr0n //; lra.
have hce : c <= e by rewrite /c ler_pdivrMr ?ltr0n //; lra.
have hInv : (1 - c)^-1 <= 1 + e.
  have hPos : 0 < 1 - c by rewrite subr_gt0.
  have hRemain : 0 <= 1 - e by rewrite subr_ge0.
  have hProduct := mulr_ge0 (ltW he) hRemain.
  rewrite -div1r ler_pdivrMr // /c.
  nra.
pose t := (2^-1 : R).
have ht : 0 < t < 1.
  by rewrite /t invr_gt0 ltr0n /= invf_lt1 ?ltr0n // ltr1n.
pose u := @AnnularCutoff.value R X _ ip n
  (@coordinate_basis R n) (@coordinate_basisP R n) t ht.
pose C := @AnnularCutoff.bound R X _ ip n
  (@coordinate_basis R n) (@coordinate_basisP R n) t ht.
have hu := @AnnularCutoff.laws R X _ ip n
  (@coordinate_basis R n) (@coordinate_basisP R n) t ht.
have hC : 0 < C := annular_cutoff_bound_positive hu.
have [w hw] := @scaled_annular_cutoff_exists R X NX hNX t u C a r hu hr.
pose delta := c * r / C.
have hDelta : 0 < delta := divr_gt0 (mulr_gt0 hc hr) hC.
exists delta; split; first exact hDelta.
move=> v hv.
have hVBound : NX v * C <= c * r.
  by move: (ltW hv); rewrite /delta ler_pdivlMr.
have hScale : (C / r) * NX v <= c.
  by rewrite mulrAC [C * NX v]mulrC ler_pdivrMr.
pose K : set XT := [set x | NX (x - a) <= r].
have hK : compact K := @finite_norm_closed_ball_compact R X n
  (@coordinate_basis R n) (@coordinate_basisP R n) NX hNX a r.
pose f (x : X) := x + w x *: v.
pose A := @scalar_coefficient_linear_map R X v.
pose Id := hom_of_linear (linear_id X).
have hA := @scalar_coefficient_linear_bound R X NX hNX v.
have hId : norm_bounded_linear NX NX Id.
  exists 1; split; first exact: ler01.
  by move=> y; rewrite /Id hom_of_linearE /= mul1r.
have hSmooth : norm_class_all_orders hNX hNX Full f.
  move=> k.
  have hIk := @norm_class_linear R X X NX NX hNX hNX Full Id k
    (fun x _ => norm_full_domain_interior NX x) hId.
  have hWk := @norm_class_postcompose_linear R X R^o X NX NS NX
    hNX hNS hNX Full w A k hA (scaled_cutoff_smooth hw k).
  exact: (norm_class_add hIk hWk).
have [D hD] := (norm_class_firstP hNX hNX Full f).1 (hSmooth 1%N).
have [Dw hDw] := (norm_class_firstP hNX hNS Full w).1
  (scaled_cutoff_smooth hw 1%N).
have hSmall x z : NX (D x z - z) <= c * NX z.
  have hI := @norm_differential_linear R X X NX NX hNX hNX Full x Id
    (norm_full_domain_interior NX x) hId.
  have hW := @norm_class_one_differential R X R^o NX NS Full
    w Dw hDw x I.
  have hWA := @norm_differential_postcompose_linear R X R^o X NX NS NX
    hNX hNS hNX Full w x (Dw x) A hA hW.
  have hSum := norm_differential_add hNX hI hWA.
  have eD := norm_differential_unique hNX hNX
    (norm_class_one_differential hD Logic.I) hSum.
  rewrite eD hom_addE hom_compE /Id hom_of_linearE /= addrAC subrr add0r.
  change (NX (Dw x z *: v) <= c * NX z).
  rewrite inner_normZ.
  have hV0 := inner_norm_nonnegative ip v.
  have hZ0 := inner_norm_nonnegative ip z.
  apply: le_trans (ler_wpM2r hV0 (scaled_cutoff_differential_bound hw hW z)) _.
  have eScale : (C / r) * NX z * NX v = (C / r) * NX v * NX z.
    by rewrite mulrAC.
  rewrite eScale.
  exact (ler_wpM2r hZ0 hScale).
have hFix x : ~ K x -> f x = x.
  move=> hx.
  have hOutside : r <= NX (x - a).
    apply: ltW; rewrite ltNge; exact/negP.
  by rewrite /f (scaled_cutoff_outer hw hOutside) scale0r addr0.
have hcBound : 0 <= c < 1 by rewrite (ltW hc) hc1.
have [g [hDiff [hF hG]]] := @euclidean_supported_small_diffeomorphism
  R n 1%N f D c K hcBound (hSmooth 1%N) hD hSmall hK hFix.
have hOne : 0 <= 1 + e := addr_ge0 ler01 (ltW he).
have hLF : Lip f (1 + e).
  split; first exact hOne.
  move=> x y _ _; rewrite !real_norm_metric_distanceE.
  apply: le_trans (hF x y) _.
  have hLe : 1 + c <= 1 + e by rewrite lerD2l.
  exact (ler_wpM2r (inner_norm_nonnegative ip (x - y)) hLe).
have hLG : Lip g (1 + e).
  split; first exact hOne.
  move=> x y _ _; rewrite !real_norm_metric_distanceE.
  apply: le_trans (hG x y) _.
  exact (ler_wpM2r (inner_norm_nonnegative ip (x - y)) hInv).
exists f, g; split=> //; split=> //; split; first by split.
split.
- move=> x hx.
  have hPlateau : NX (x - a) <= t * r by rewrite /t mulrC.
  by rewrite /f (scaled_cutoff_inner hw hPlateau) scale1r.
- move=> x hx; apply: hFix => hKx.
  by have := lt_le_trans hx hKx; rewrite ltxx.
Qed.
End NuSubmanifoldSupportedTranslation.
