(** MK2, Lemma 3.2(1). The actual normal bundle tangent is the
    image of the tangent-normal linear map specified in the text. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Bilinear Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness EuclideanBlockLinearMaps EuclideanBundleUP
  EuclideanSubmanifoldUP TangentConeUP NormalConeUP TangentConeBasic TangentDifferentialImage
  NormDifferentialUP.
From Federer Require Import SubmanifoldOsculatingNormalCoordinates.
From Federer Require Import EuclideanProductTangent.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import NormalFrameBundleDifferential NormalFrameShapeDerivative NormalBundleTangentImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalBundleTangent.
Variables (R : realType) (n m : nat).
Local Notation r := (n-m)%N.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R (n+n)).
Local Notation C := (R_n R r).
Local Notation Z := (R_n R (n+r)).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation p := (@euclidean_first_block_map R n n).
Local Notation q := (@euclidean_last_block_map R n n).
Local Notation i := (@euclidean_first_injection_map R n n).
Local Notation j := (@euclidean_last_injection_map R n n).
Local Notation pc := (@euclidean_first_block_map R n r).
Local Notation qc := (@euclidean_last_block_map R n r).
Local Notation ic := (@euclidean_first_injection_map R n r).
Local Notation jc := (@euclidean_last_injection_map R n r).
Local Notation Tan M a := (norm_tangent_cone (N n) M a).
Local Notation Nor M a := (inner_normal_cone (N n) P M a).
Local Notation Bundle M := (@euclidean_normal_bundle R n M).

(** Source for [mk2_3_2_normal_bundle_tangent]: MK2 3.2(1),
    Tan(Nor(M),(a,v)) = im L_a(v). Choose R_x by the osculating
    frame, differentiate phi at the coordinates of (a,v), and use
    the n-dimensional normal bundle in Federer 3.1.21. *)
Theorem mk2_3_2_normal_bundle_tangent (M : set X) (a0 : Y)
    (b : X -> X -> X) (Q : Hom X X) :
  @is_euclidean_submanifold R n m 2 M -> Bundle M a0 ->
  @is_local_second_fundamental_form R n M (p a0) b ->
  (forall t,Tan M (p a0) t -> Tan M (p a0) (Q t)) ->
  (forall t u,Tan M (p a0) t -> Tan M (p a0) u -> P (Q t) u = P (b t u) (q a0)) ->
  forall w, norm_tangent_cone (N (n+n)) (Bundle M) a0 w <->
    exists z, Tan M (p a0) (p z) /\ Nor M (p a0) (q z) /\ mk2_normal_bundle_linear_model Q z = w.
Proof.
move=> hM ha hb hQT hQ w.
apply: (@mk2_normal_bundle_dimension_image R n m M a0 Q hM ha _ w).
move=> u ht hu.
pose a := p a0.
have haM : M a := ha.1.
have [_ [U [F [D [hUa [_ [hD [_ [hRange hOsc]]]]]]]]] :=
  @federer_5_4_12_local_osculating_normal_coordinates R n m 0 M a hM haM.
have haU := norm_domain_interior_member (hN n) hUa.
have [y hy] := (hRange a haU haM (q a0)).1 ha.2.
have [y' hy'] := (hRange a haU haM (q u)).1 hu.
have hp1 x : pc (ic x) = x := @euclidean_first_block_injectionK R n r x.
have hp2 c : pc (jc c) = 0 := @euclidean_first_block_last_injection R n r c.
have hq1 x : qc (ic x) = 0 := @euclidean_last_block_first_injection R n r x.
have hq2 c : qc (jc c) = c := @euclidean_last_block_injectionK R n r c.
have hP x c : pc (ic x+jc c) = x.
  by rewrite (linD (hom_linear pc)) hp1 hp2 addr0.
have hC x c : qc (ic x+jc c) = c.
  by rewrite (linD (hom_linear qc)) hq1 hq2 add0r.
pose z0 := ic a + jc y.
pose z := ic (p u) + jc y'.
have hpc0 : pc z0 = a := hP a y.
have hqc0 : qc z0 = y := hC a y.
have hpcz : pc z = p u := hP (p u) y'.
have hqcz : qc z = y' := hC (p u) y'.
have hF : has_norm_differential (N n) (@EuclideanHomOperator.euclidean_operator_norm R r n)
    U F (pc z0) D by rewrite hpc0.
have [L [hL hSpec]] := @mk2_normal_frame_bundle_differential R n r U F z0 D hF.
pose phi : Z -> Y := fun x=>i (pc x)+j (F (pc x) (qc x)).
pose V : set Z := [set x | U (pc x)].
pose S : set Z := [set x | M (pc x)].
have hBlocks (x : Y) : x = i (p x)+j (q x) := @euclidean_block_linear_decomposition R n n x.
have hPhi : phi z0 = a0.
  by rewrite /phi hpc0 hqc0 hy /a -hBlocks.
have hz : norm_tangent_cone (N (n+r)) S z0 z.
  apply/(@euclidean_product_full_factor_tangent R n r M z0 z).
  by rewrite hpc0 hpcz.
have hIm := @norm_differential_tangent_image R Z Y (N (n+r)) (N (n+n))
  (hN (n+r)) (hN (n+n)) V S phi z0 L hL z hz.
have hImageToBundle : phi @` (S `&` V) `<=` Bundle M.
  move=> x [s [hs hV] <-].
  have ei y0 : p (i y0) = y0 := @euclidean_first_block_injectionK R n n y0.
  have ej y0 : p (j y0) = 0 := @euclidean_first_block_last_injection R n n y0.
  have fi y0 : q (i y0) = 0 := @euclidean_last_block_first_injection R n n y0.
  have fj y0 : q (j y0) = y0 := @euclidean_last_block_injectionK R n n y0.
  change (M (p (phi s)) /\ Nor M (p (phi s)) (q (phi s))).
  rewrite /phi (linD (hom_linear p)) (linD (hom_linear q)) ei ej fi fj addr0 add0r.
  split; first exact hs.
  apply/(hRange (pc s) hV hs _); by exists (qc s).
have hDer : D (p u) y = -Q (p u).
  apply: (@mk2_osculating_normal_shape_derivative R n m r M U a F D y b Q hM haM hb).
  - move=> x hx hBx; apply/(hRange x hx hBx _); by exists y.
  - exact hD.
  - move=> t hT; split; [exact: hOsc | exact: hQT].
  - by move=> t u0 hT hU; rewrite hy; exact: hQ.
  exact ht.
have [hLp hLq] := hSpec z.
rewrite hpc0 hqc0 hpcz hqcz hy' hDer in hLq.
rewrite hpcz in hLp.
have [hMp hMq] := @mk2_normal_bundle_linear_model_blocks R n Q u.
have hMatch : L z = mk2_normal_bundle_linear_model Q u.
  rewrite (hBlocks (L z)) (hBlocks (mk2_normal_bundle_linear_model Q u)).
  by rewrite hLp hLq hMp hMq.
rewrite hPhi hMatch in hIm.
exact (norm_tangent_mono hImageToBundle hIm).
Qed.
End NormalBundleTangent.
