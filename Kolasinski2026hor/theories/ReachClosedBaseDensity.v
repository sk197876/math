(** MK2, Corollary 3.17. The positive-radius closed base
    ball is the closure of its open base ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP.
From MK2 Require Import ReachGraphDomain.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Lemma mk2_closed_base_interior_approach (R : realType) m (c x : R_n R m) (r : \bar R) :
  (0 < r)%E -> mk2_graph_closed_base c r x ->
  forall eps : R, 0<eps -> exists z, mk2_graph_open_base c r z /\
    inner_norm (@euclidean_inner_productP R m) (z-x)<eps.
Proof.
pose hV := @euclidean_inner_productP R m.
pose N := inner_norm hV.
case: r=> [r| |] hr hx eps he.
- have hr0 : 0<r by move: hr; rewrite lte_fin.
  have hn := inner_norm_nonnegative hV (x-c).
  have hx' : N (x-c)<=r.
    have h : ((N (x-c))%:E<=r%:E)%E := hx.
    by move: h; rewrite lee_fin.
  pose s := Num.min (1/2:R) (eps/(r+1)).
  have hs : 0<s.
    rewrite /s lt_min; apply/andP; split.
    + by rewrite divr_gt0 ?ltr0n.
    + by rewrite divr_gt0 // addr_gt0 ?ltr01.
  have hs1 : s<=1/2 by rewrite /s ge_min lexx.
  have hsR : s<=eps/(r+1) by rewrite /s ge_min lexx orbT.
  have hsLt : s<1.
    apply: le_lt_trans hs1 _.
    by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
  have hOne : 0<=1-s by rewrite subr_ge0 (ltW hsLt).
  pose z := x-s*:(x-c).
  have hZc : z-c=(1-s)*:(x-c).
    by rewrite /z addrAC scalerBl scale1r.
  have hZx : z-x=-(s*:(x-c)).
    by rewrite /z addrAC subrr add0r.
  exists z; split.
  + change (is_true ((N (z-c))%:E<r%:E)%E).
    rewrite lte_fin hZc /N (real_seminorm_scale (inner_norm_real_norm hV).1) (ger0_norm hOne).
    apply: le_lt_trans (ler_wpM2l hOne hx') _.
    rewrite -{2}(mul1r r) (ltr_pM2r hr0) ltrBlDr ltrDl.
    exact hs.
  + change (is_true (N (z-x)<eps)).
    rewrite hZx /N (real_seminorm_negate (inner_norm_real_norm hV).1)
      (real_seminorm_scale (inner_norm_real_norm hV).1) (ger0_norm (ltW hs)).
    have hBound : s*(r+1)<=eps.
      move: hsR; by rewrite ler_pdivlMr ?addr_gt0 ?ltr01.
    apply: lt_le_trans _ hBound.
    by rewrite (ltr_pM2l hs); apply: le_lt_trans hx' _; rewrite ltrDl ltr01.
- exists x; split; first exact: ltry.
  by rewrite subrr inner_norm0.
- by move: hr; rewrite ltNge leNye.
Qed.
