(** Federer (1969), 3.1.21, pp. 233--234. Tangents of products
    with an unrestricted Euclidean factor, used in MK2 3.2(1). *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP GrassmannAbbreviations
  EuclideanInnerProduct InnerProductUP InnerNorm InnerNormInequalities
  HilbertFormCompactness EuclideanBlockCoordinates EuclideanBlockLinearMaps
  EuclideanBlockProjection EuclideanBlockNorms EuclideanBoundedCartesianProduct
  TangentConeUP TangentConeBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [norm_tangent_large_multiplier]: Federer 3.1.21,
    p. 233, the definition of the tangent cone by dilated secants.
    Supporting observation that the multiplier can be taken arbitrarily large. *)
Lemma norm_tangent_large_multiplier (R : realType) (X : lmodType R)
    (N : X -> R) (hN : is_real_norm N) (S : set X) (a v : X) (e d B : R) :
  norm_tangent_cone N S a v -> 0 < e -> 0 < d -> 0 < B ->
  exists x r, S x /\ B < r /\ N (x-a) < e /\ N (r*:(x-a)-v) < d.
Proof.
move=> hv he hd hB.
case: (eqVneq v 0) hv => [-> hv|hv0 hv].
- have hR : 0 < B+1 := addr_gt0 hB ltr01.
  have he' : 0 < Num.min e (d/(B+1)) by rewrite lt_min he divr_gt0.
  have [x [r [hx [_ [hxa _]]]]] := hv _ he'.
  move: hxa; rewrite lt_min => /andP [hxE hxD].
  exists x,(B+1); split=> //; split; first by rewrite ltrDl.
  split=> //.
  rewrite subr0 (real_seminorm_scale hN.1) (ger0_norm (ltW hR)) mulrC.
  by move: hxD; rewrite ltr_pdivlMr.
have hvN : 0 < N v by rewrite (real_norm_positive hN.1 hN.2).
have hEB : 0 < N v / (2*B) by rewrite divr_gt0 // mulr_gt0 // ltr0n.
have hDN : 0 < N v/2 by rewrite divr_gt0 // ltr0n.
have he' : 0 < Num.min e (N v/(2*B)) by rewrite lt_min he hEB.
have hd' : 0 < Num.min d (N v/2) by rewrite lt_min hd hDN.
have [x [r [hx [hr [hxe hxd]]]]] := (@norm_tangent_two_radii R X N S a v).1 hv
  _ _ he' hd'.
move: hxe hxd; rewrite !lt_min => /andP [hxE hxB] /andP [hxD hxN].
exists x,r; split=> //; split; last by split.
case: (ltP B r)=> // hle.
have hNR := real_seminorm_triangle hN.1 (v-r*:(x-a)) (r*:(x-a)).
rewrite subrK (real_seminorm_subtract hN.1) (real_seminorm_scale hN.1) (ger0_norm (ltW hr)) in hNR.
have hR := ler_wpM2r (real_seminorm_nonnegative hN.1 (x-a)) hle.
have hBN : N (x-a)*(2*B) < N v by move: hxB; rewrite ltr_pdivlMr // mulr_gt0 // ltr0n.
by lra.
Qed.

(** Source for [euclidean_product_full_factor_tangent]: Federer
    3.1.21, pp. 233--234, the tangent-cone definition and its use for
    manifold and bundle tangents. The unrestricted block permits a
    simultaneous secant with exact second velocity. This is the
    product tangent of the domain of the map in MK2 3.2(1). *)
Theorem euclidean_product_full_factor_tangent (R : realType) (n r : nat)
    (M : set (R_n R n)) (a v : R_n R (n+r)) :
  norm_tangent_cone (inner_norm (@euclidean_inner_productP R (n+r)))
    [set z | M (@euclidean_first_block_map R n r z)] a v <->
  norm_tangent_cone (inner_norm (@euclidean_inner_productP R n)) M
    (@euclidean_first_block_map R n r a) (@euclidean_first_block_map R n r v).
Proof.
pose p := @euclidean_first_block_map R n r.
pose q := @euclidean_last_block_map R n r.
pose N := inner_norm (@euclidean_inner_productP R n).
pose K := inner_norm (@euclidean_inner_productP R r).
pose L := inner_norm (@euclidean_inner_productP R (n+r)).
have hp x : N (p x) <= L x.
  rewrite -(ler_sqr (inner_norm_nonnegative (@euclidean_inner_productP R n) _)
    (inner_norm_nonnegative (@euclidean_inner_productP R (n+r)) _)).
  rewrite /N /L !inner_norm_sqr (@euclidean_block_split_inner R n r x x).
  rewrite lerDl.
  exact: euclidean_inner_nonnegative.
have pB := linB (hom_linear p).
have qB := linB (hom_linear q).
have pZ := linZ (hom_linear p).
have qZ := linZ (hom_linear q).
split.
- move=> hv e he.
  have [z [s [hz [hs [hza hzv]]]]] := hv e he.
  exists (p z),s; split=> //; split=> //; split.
  + by rewrite -pB; exact: le_lt_trans (hp _) hza.
  by rewrite -pB -pZ -pB; exact: le_lt_trans (hp _) hzv.
move=> hv e he.
have he2 : 0 < e/2 by rewrite divr_gt0 // ltr0n.
pose B := 1+K (q v)/(e/2).
have hK : 0 <= K (q v) := inner_norm_nonnegative _ _.
have hKB : 0 <= K (q v)/(e/2) := divr_ge0 hK (ltW he2).
have hB : 0 < B by rewrite /B; lra.
have [x [s [hx [hsB [hxa hxv]]]]] := norm_tangent_large_multiplier
  (inner_norm_real_norm (@euclidean_inner_productP R n)) hv he2 he hB.
have hs : 0 < s := lt_trans hB hsB.
pose z := @euclidean_block_join R n r (x, q a+s^-1*:q v).
have hpz : p z=x.
  exact (congr1 fst (@euclidean_block_joinK R n r (x, q a+s^-1*:q v))).
have hqz : q z=q a+s^-1*:q v.
  exact (congr1 snd (@euclidean_block_joinK R n r (x, q a+s^-1*:q v))).
have hqza : q (z-a)=s^-1*:q v by rewrite qB hqz addrAC subrr add0r.
have hs0 : s != 0 by rewrite gt_eqF.
have hqv : q (s*:(z-a)-v)=0.
  by rewrite qB qZ hqza scalerA mulfV // scale1r subrr.
have hKsmall : K (q (z-a)) < e/2.
  have hInv : 0 <= s^-1 by rewrite invr_ge0; exact: ltW hs.
  have hUpper : K (q v)/(e/2) < s.
    apply: le_lt_trans _ hsB.
    rewrite /B; lra.
  rewrite /K hqza (real_seminorm_scale (inner_norm_real_norm (@euclidean_inner_productP R r)).1)
    (ger0_norm hInv) ltr_pdivrMl //.
  by move: hUpper; rewrite ltr_pdivrMr.
exists z,s; split.
- change (M (p z)); by rewrite hpz.
split=> //; split.
- apply: le_lt_trans (euclidean_block_norm_triangle (z-a)) _.
  change (N (p (z-a))+K (q (z-a))<e).
  rewrite pB hpz.
  apply: lt_le_trans (ltrD hxa hKsmall) _.
  by lra.
apply: le_lt_trans (euclidean_block_norm_triangle (s*:(z-a)-v)) _.
change (N (p (s*:(z-a)-v))+K (q (s*:(z-a)-v))<e).
rewrite pB pZ pB hpz hqv /K
  (real_seminorm_zero (inner_norm_real_norm (@euclidean_inner_productP R r)).1) addr0.
exact hxv.
Qed.
