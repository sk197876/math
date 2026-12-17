(** Federer (1969), 4.3.16, p. 457. The uniform estimate on a
    compact integral representative extends to compact integral-flat
    inputs by the density of 4.1.24, p. 382. *)
From mathcomp Require Import all_boot all_order all_algebra finmap ring
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentBoundary CurrentMassSealed CurrentMassBasic CurrentSupportExtensionality
  FlatCurrentsUP FlatCurrentUnion FlatCurrentBoundary CurrentLocallyFlatBoundary
  SmoothCompactSet LipschitzUP LipschitzBasic
  CurrentLipschitzCompactImage CurrentNormalLipschitzMassBound
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary RectifiableCurrentPushforward
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentUnionInclusions
  RectifiableCurrentBasic RectifiableCurrentApproximationUP
  IntegralCurrentFlatDensity IntegralFlatSizeUP IntegralFlatSizeSealed
  LocalFlatCurrentNeighbourhood CurrentTangentIntegralHomotopyNear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentIntegralFlatHomotopyNear.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n p d : nat.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation T i := (real_norm_metric_space (hN i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i j := (@current_space R h2 i (Full i) (hFull i) j).
Local Notation M i j := (@CurrentMass.value R h2 i j (Full i) (hFull i)).
Local Notation bd i j := (@current_boundary R h2 i j (Full i) (hFull i)).
Local Notation Flat i j := (@is_flat_current R h2 i j (Full i) (hFull i)).
Local Notation Rect i j := (@is_rectifiable_current R h2 i (Full i) (hFull i) j).
Local Notation RectK j K := (@is_rectifiable_current_supported_in R h2 n j (Full n) (hFull n) K).
Local Notation FlatK j K := (@is_flat_current_supported_in R h2 n j (Full n) (hFull n) K).
Local Notation IFlatK K := (@is_integral_flat_current_supported_in R h2 n (Full n) (hFull n) d K).
Local Notation Near := (@local_flat_current_near R h2 p d (Full p) (hFull p)).
Local Notation Range := (fun (_ : X n) (_ : True) => (Logic.I : True)).
Local Notation Lip f := (@is_locally_metric_lipschitz R (T n) (T p) (Full n) f).
Local Notation Global f L := (@is_metric_lipschitz_bound R (T n) (T p) (Full n) f L).
Local Notation Img j f hf Q hQ := (@CurrentFlatLipschitzPushforward.value R h2 n p j
  (Full n) (Full p) (hFull n) (hFull p) f Range hf Q hQ).
Local Notation hImg j f hf Q hQ := (@CurrentFlatLipschitzPushforward.laws R h2 n p j
  (Full n) (Full p) (hFull n) (hFull p) f Range hf Q hQ).

Variable K : smooth_compact_set (hN n) (Full n).

Local Lemma current_tangent_image_pair_mass j (f : X n -> X p) (hf : Lip f)
    (A : C n j) (hA : RectK j K A) (L : R) :
  Global f L ->
  let hQ : Flat n j A := ex_intro _ K (rectifiable_current_flat_supported hA) in
  Rect p j (Img j f hf A hQ) /\ (M p j (Img j f hf A hQ) <= (L^+j)%:E * M n j A)%E.
Proof.
move=> hL hQ.
have hAK := @rectifiable_current_flat_supported R h2 n j (Full n) (hFull n) K A hA.
have hA' : Rect n j A := ex_intro _ K hA.
pose J' := @current_lipschitz_compact_image R n p
  (Full n) (Full p) (hFull n) f Range hf K.
split.
  have hRect := @rectifiable_current_lipschitz_pushforward R h2 n p j
    (Full n) (Full p) (hFull n) (hFull p) f Range hf K A hQ hA.
  exists J'; exact hRect.
apply: (@current_flat_lipschitz_image_mass_bound R h2 n p j
  (Full n) (Full p) (hFull n) (hFull p) f Range hf K A (Img j f hf A hQ) L hAK
  (rectifiable_current_is_flat_finite_mass hA').2 ((hImg j f hf A hQ).2 K hAK)).
by split; [exact: hL.1|move=> x y _ _; exact: hL.2 x y Logic.I Logic.I].
Qed.

(** Source for [current_tangent_image_pair_near]: the mass and
    boundary image laws of Federer 4.1.14, pp. 370–371, for a
    compact rectifiable pair in the convergence on p. 457. *)
Local Lemma current_tangent_image_pair_near (f : X n -> X p) (hf : Lip f) L delta
    (Q P : C n d) (hQ : Flat n d Q) (hP : Flat n d P)
    (A : C n d) (B : C n d.+1) :
  RectK d K A -> RectK d.+1 K B -> Q-P = A+bd n d B ->
  1 <= L -> Global f L ->
  (M n d A + M n d.+1 B < (delta/L^+d.+1)%:E)%E ->
  forall W, Near W delta (Img d f hf Q hQ-Img d f hf P hP).
Proof.
move=> hA hB e hL1 hL hMass W.
pose hAF : Flat n d A := ex_intro _ K (rectifiable_current_flat_supported hA).
pose hBF : Flat n d.+1 B := ex_intro _ K (rectifiable_current_flat_supported hB).
pose hBd := @flat_current_boundary R h2 n d (Full n) (hFull n) B hBF.
pose hSum := @flat_current_linear_combination R h2 n d (Full n) (hFull n) 1 A (bd n d B) hAF hBd.
have eSum : 1 *: A+bd n d B = Q-P by rewrite scale1r e.
have hDiff : Flat n d (Q-P) by rewrite -eSum.
have eI := @current_flat_lipschitz_pushforward_congruence R h2 n p d
  (Full n) (Full p) (hFull n) (hFull p) f Range hf _ _ hSum hDiff eSum.
have eLin := @current_flat_lipschitz_pushforward_linear R h2 n p d
  (Full n) (Full p) (hFull n) (hFull p) f Range hf 1 A (bd n d B) hAF hBd.
have eSub := @current_flat_lipschitz_pushforward_subtract R h2 n p d
  (Full n) (Full p) (hFull n) (hFull p) f Range hf Q P hQ hP hDiff.
have eBd := @current_flat_lipschitz_pushforward_boundary R h2 n p d
  (Full n) (Full p) (hFull n) (hFull p) f Range hf B hBF hBd.
have eImage : Img d f hf Q hQ-Img d f hf P hP =
    Img d f hf A hAF+bd p d (Img d.+1 f hf B hBF).
  by rewrite -eSub -eI eLin scale1r eBd.
have [hRA hMA] := @current_tangent_image_pair_mass d f hf A hA L hL.
have [hRB hMB] := @current_tangent_image_pair_mass d.+1 f hf B hB L hL.
pose c := L^+d.+1.
have hc : 0 < c := exprn_gt0 _ (lt_le_trans ltr01 hL1).
have hMA' : (M p d (Img d f hf A hAF) <= c%:E * M n d A)%E.
  have hPower : ((L^+d)%:E <= c%:E)%E.
    by rewrite lee_fin; exact: (@ler_weXn2l R L hL1 d d.+1 (leqnSn d)).
  exact: (le_trans hMA (lee_wpmul2r (current_mass_nonnegative A) hPower)).
exists (Img d f hf A hAF), (Img d.+1 f hf B hBF); split=> //; split=> //; split.
- apply: le_lt_trans (leeD hMA' hMB) _.
  rewrite -(ge0_muleDr _ (current_mass_nonnegative A) (current_mass_nonnegative B)).
  have hcF : (c%:E \is a fin_num)%E by [].
  have hcE : (0 < c%:E)%E by rewrite lte_fin.
  have eδ : (c%:E * (delta/c)%:E)%E = delta%:E.
    by rewrite -EFinM mulrC divfK ?gt_eqF.
  by rewrite -eδ (lte_pmul2l hcF hcE).
- have eCancel (x y : C p d) : x+y-x-y = 0 by rewrite [x+y]addrC addrK subrr.
  have eResidual : (Img d f hf Q hQ-Img d f hf P hP)-Img d f hf A hAF-
      bd p d (Img d.+1 f hf B hBF) = 0.
    by rewrite eImage eCancel.
  change ((@current_support R h2 p (Full p) (hFull p) d)
    ((Img d f hf Q hQ-Img d f hf P hP)-Img d f hf A hAF-
       bd p d (Img d.+1 f hf B hBF)) `<=` ~` W).
  rewrite eResidual.
  move=> y hy _.
  exact: ((@current_empty_support_iff_zero R h2 p d (Full p) (hFull p) 0).2 erefl y hy).
Qed.

(** Source for [current_tangent_integral_flat_homotopy_near]: the
    compact uniform image convergence of Federer 4.3.16, p. 457.
    Its uniform modulus follows from a single integral approximation
    as in 4.1.24, p. 382, and a straight homotopy on that approximation. *)
Theorem current_tangent_integral_flat_homotopy_near (Q : C n d) (hQ : IFlatK K Q)
    (hQF : Flat n d Q) (L delta : R) :
  1 <= L -> 0 < delta ->
  exists e : R, 0 < e /\
    forall (f g : X n -> X p) (hf : Lip f) (hg : Lip g),
      Global f L -> Global g L ->
      (forall x, smooth_compact_carrier K x -> N p (g x-f x) <= e) ->
      forall W, Near W delta (Img d g hg Q hQF-Img d f hf Q hQF).
Proof.
move=> hL hDelta.
pose eps := delta/3.
have heps : 0 < eps by rewrite /eps divr_gt0 ?ltr0n.
pose eta := eps/L^+d.+1.
have hL0 : 0 < L := lt_le_trans ltr01 hL.
have heta : 0 < eta := divr_gt0 heps (exprn_gt0 _ hL0).
have heta2 : 0 < eta/2 by rewrite divr_gt0 ?ltr0n.
have [P [hP [hDiff hSmall]]] := @integral_current_dense_integral_flat_size R h2 n d
  (Full n) (hFull n) K Q hQ (eta/2) heta2.
have hPi : @is_integral_current R h2 n (Full n) (hFull n) d P := ex_intro _ K hP.
pose hPF := (rectifiable_current_is_flat_finite_mass (integral_current_is_rectifiable hPi)).1.
pose size := @IntegralFlatSize.value R h2 n d (Full n) (hFull n) K (Q-P) hDiff.
have [A [B [hA [hB [eDiff hCost]]]]] := @integral_flat_size_approximate R h2 n d
  (Full n) (hFull n) K (Q-P) size (@IntegralFlatSize.laws R h2 n d (Full n) (hFull n) K (Q-P) hDiff)
  (eta/2) heta2.
have hCost' : (M n d A+M n d.+1 B < eta%:E)%E.
  apply: lt_trans hCost _.
  by rewrite lte_fin {2}[eta]splitr ltrD2r.
have [c [hc eCost]] := @current_tangent_integral_homotopy_cost_value R h2 n d P L hPi
  (le_trans ler01 hL).
pose e := eps/(c+1).
have hc1 : 0 < c+1 := ltr_wpDl hc ltr01.
have he : 0 < e := divr_gt0 heps hc1.
exists e; split=> // f g hf hg hF hG hDisp W.
have hHom : (e%:E * @current_tangent_integral_homotopy_cost R h2 n d P L < eps%:E)%E.
  have eProd : e*(c+1)=eps by rewrite /e divfK ?gt_eqF.
  rewrite eCost -EFinM lte_fin -eProd.
  by rewrite ltr_pM2l // -{1}[c]addr0 ltrD2l.
have hGQP := @current_tangent_image_pair_near g hg L eps Q P hQF hPF A B
  hA hB eDiff hL hG hCost' W.
have hFQP := @current_tangent_image_pair_near f hf L eps Q P hQF hPF A B
  hA hB eDiff hL hF hCost' W.
have hMiddle := @current_tangent_integral_homotopy_near R h2 n p d P hPi f g hf hg
  K L e eps W hP hF hG (ltW he) hDisp hHom.
have hNeg := @local_flat_current_near_negate R h2 p d (Full p) (hFull p) W eps _ hFQP.
have hSum := @local_flat_current_near_add R h2 p d (Full p) (hFull p) W (eps+eps) eps _ _
  (@local_flat_current_near_add R h2 p d (Full p) (hFull p) W eps eps _ _ hGQP hMiddle) hNeg.
have eEps : eps+eps+eps = delta by rewrite /eps; field; rewrite ?pnatr_eq0.
rewrite eEps opprB !addrA !subrK in hSum.
exact: hSum.
Qed.
End CurrentTangentIntegralFlatHomotopyNear.
