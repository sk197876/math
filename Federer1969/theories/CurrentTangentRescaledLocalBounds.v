(** Federer (1969), 4.3.16, pp. 456–457. On every fixed
    bounded source set the rescaled proper maps have a common
    Lipschitz bound and approach the differential uniformly. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets reals topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws NormDifferentialLipschitzBound LipschitzUP LipschitzBasic
  MetricLocalLipschitzComposition CurrentTangentRescalingMap CurrentTangentChartScaling.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentRescaledLocalBounds.
Variable R : realType.
Variables n p : nat.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation T d := (real_norm_metric_space (hN d)).
Local Notation Full d := (@setT (X d)).
Local Notation Lip i j := (@is_locally_metric_lipschitz R (T i) (T j) (Full i)).
Variable f : X n -> X p.
Hypothesis hf : Lip n p f.
Variable b : X n.
Local Notation g := (@current_tangent_chart_rescale R n p f b).
Local Notation Ball M := [set x : T n | N n x <= M].

(** Source for [current_tangent_rescaled_map_local]: the affine
    changes of variables in Federer 4.3.16, p. 456 preserve the
    original local Lipschitz condition of 2.2.7, p. 64. *)
Lemma current_tangent_rescaled_map_local r : 0 < r -> Lip n p (g r).
Proof.
move=> hr.
pose a x := b+r^-1*:x.
pose c y := r*:(y-f b).
have hrI : 0 < r^-1 by rewrite invr_gt0.
have eA : a = (fun x => r^-1*:(x-(-(r*:b)))).
  by apply: funext=> x; rewrite /a opprK scalerDr scalerA mulVf ?gt_eqF // scale1r addrC.
have hA : Lip n n a.
  rewrite eA; exact: (@current_tangent_rescale_map_local R n (-(r*:b)) r^-1 hrI).
have hC : Lip p p c := @current_tangent_rescale_map_local R p (f b) r hr.
have hFA := @metric_local_lipschitz_composition R (T n) (T n) (T p)
  (Full n) (Full n) a f (fun _ _ => Logic.I) hA hf.
exact: (@metric_local_lipschitz_composition R (T n) (T p) (T p)
  (Full n) (Full p) (fun x => f (a x)) c (fun _ _ => Logic.I) hFA hC).
Qed.

Local Lemma current_tangent_input_distance r (hr : 0 < r) x y :
  N n ((b+r^-1*:x)-(b+r^-1*:y)) = r^-1 * N n (x-y).
Proof.
have e : (b+r^-1*:x)-(b+r^-1*:y) = r^-1*:(x-y).
  by rewrite opprD addrACA subrr add0r scalerBr.
by rewrite e (real_seminorm_scale (hN n).1) ger0_norm ?invr_ge0 ?ltW.
Qed.

(** Source for [current_tangent_rescaled_map_common_bound]: the
    common Lipschitz bound on each compact set in Federer 4.3.16,
    p. 457. Choose one Lipschitz neighbourhood of b, and take
    r large enough to put the rescaled source set inside it. *)
Theorem current_tangent_rescaled_map_common_bound :
  exists L : R, 1 <= L /\ forall M : R, 0 <= M -> exists s : R, 0 < s /\
    forall r, s <= r -> @is_metric_lipschitz_bound R (T n) (T p) (Ball M) (g r) L.
Proof.
have [U [hU [l [hl hLip]]]] := @hf b Logic.I.
have [rho hRho hIn] := (metricType_numDomainType.nbhs_mdistP (b : T n) U).1 hU.
pose L := Num.max 1 l.
have hL : 1 <= L by rewrite /L le_max lexx.
exists L; split=> // M hM.
pose s := (M+1)/rho.
have hs : 0 < s := divr_gt0 (ltr_wpDl hM ltr01) hRho.
exists s; split=> // r hr.
have hr0 := lt_le_trans hs hr.
have hrI : 0 <= r^-1 by rewrite invr_ge0; exact: ltW hr0.
have hHere x : Ball M x -> (Full n `&` U) (b+r^-1*:x).
  move=> hx; split; first exact: Logic.I.
  apply: hIn.
  change (mdist (b : T n) (b+r^-1*:x) < rho).
  have e : b+r^-1*:x-b = r^-1*:x by rewrite [b+_]addrC addrK.
  rewrite metric_sym real_norm_metric_distanceE e
    (real_seminorm_scale (hN n).1) (ger0_norm hrI)
    mulrC ltr_pdivrMr //.
  apply: le_lt_trans hx _.
  have hr' : M+1 <= rho*r by move: hr; rewrite /s (ler_pdivrMr _ _ hRho) mulrC.
  have hM1 : M < M+1 by rewrite -{1}[M]addr0 ltrD2l ltr01.
  exact: lt_le_trans hM1 hr'.
split; first exact: le_trans ler01 hL.
move=> x y hx hy.
have hCase := hLip.2 _ _ (@hHere x hx) (@hHere y hy).
rewrite !real_norm_metric_distanceE current_tangent_input_distance // in hCase.
have hScaled := ler_wpM2l (ltW hr0) hCase.
rewrite (mulrCA r l) [r*(r^-1*_)]mulrA mulfV ?mul1r ?gt_eqF // in hScaled.
rewrite !real_norm_metric_distanceE current_tangent_chart_difference_norm //.
have hN0 : 0 <= N n (x-y) := real_seminorm_nonnegative (hN n).1 _.
have hlL : l <= L by rewrite /L le_max lexx orbT.
exact: (le_trans hScaled (ler_wpM2r hN0 hlL)).
Qed.
End CurrentTangentRescaledLocalBounds.
