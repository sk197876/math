(** Federer (1969), 4.3.18, p. 459. The slab estimates hold
    at good slice levels. The comparable-scale bound in 4.3.16
    gives the stated limit through all positive real scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws CurrentSpaces CurrentDilation DeformationTheoremDilation
  CurrentTangentLocalFlat CurrentTangentRescaling CurrentOrientedCone
  CurrentTangentScaleComposition CurrentTangentDilationContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentGoodScales.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Near := (@current_local_flat_near R h2 n m).
Local Notation Dil t ht P := (@current_dilation R h2 n m t ht P).
Local Notation Rescale b r hr T := (@current_tangent_rescale R h2 n m b r hr T).

(** Source for [current_tangent_good_scales_limit]: the passage
    from almost every slice height to the full limit in Federer
    4.3.18, p. 459. A good scale in [s,2s] suffices by the
    dilation estimate of 4.3.16, p. 456. *)
Lemma current_tangent_good_scales_limit (b : X) (T Q : C) :
  @is_oriented_current_cone R h2 n m Q ->
  (forall (W : set XT), open W -> compact (closure W) ->
    forall delta, 0 < delta -> exists L : R, 0 < L /\
    forall s, L <= s -> exists (r : R) (hr : 0 < r),
      s <= r <= 2*s /\ Near W delta (Rescale b r hr T - Q)) ->
  @is_current_local_flat_limit_at_infinity R h2 n m (fun r hr => Rescale b r hr T) Q.
Proof.
move=> hQ hGood W hW hWC delta hd.
have hhalf : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
have [V [eta [hV [hVC [he hNear]]]]] :=
  @current_dilation_near_uniform R h2 n m W delta (1/2) 1 hWC hd hhalf.
have [L [hL hVGood]] := hGood V hV hVC eta he.
exists L; split=> // s hs hLs.
have [r [hr [/andP [hsr hrs] hSmall]]] := hVGood s hLs.
have ht : 0 < s/r := divr_gt0 hs hr.
have hLow : 1/2 <= s/r.
  have hTwo : 0 < (2:R) by rewrite ltr0n.
  rewrite (ler_pdivlMr _ _ hr) mul1r [(2:R)^-1*r]mulrC (ler_pdivrMr _ _ hTwo).
  by rewrite mulrC.
have hHigh : s/r <= 1 by rewrite (ler_pdivrMr _ _ hr) mul1r.
have h := hNear (Rescale b r hr T-Q) (s/r) ht hLow hHigh hSmall.
rewrite current_dilation_subtract (hQ _ ht) in h.
have hRescale : Dil (s/r) ht (Rescale b r hr T) = Rescale b s hs T.
  rewrite /current_tangent_rescale current_dilation_compose.
  apply: deformation_dilation_congr.
  by rewrite divfK ?gt_eqF.
by rewrite hRescale in h.
Qed.
End CurrentTangentGoodScales.
