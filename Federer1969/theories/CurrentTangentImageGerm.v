(** Federer (1969), 4.3.16, pp. 456–457. On a bounded target
    region the proper locally Lipschitz chart image is determined
    by a compact source cut containing all relevant inverse images. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness LipschitzUP CurrentSpaces CurrentProperSupport
  CurrentProperSupportLinear CurrentSupportGeometry CurrentSupportNegate
  FlatCurrentsUP FlatCurrentFinite FlatCurrentUnion
  CurrentLipschitzPushforwardUP CurrentLipschitzPushforwardSealed
  CurrentLipschitzPushforwardBasic CurrentLipschitzImageLinear
  CurrentLipschitzImageSupport CurrentFlatLipschitzPushforwardSealed
  CurrentTangentFundamentalCut EuclideanFundamentalCurrent
  IntegralCurrentClassesUP IntegralCurrentLocalClasses.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentImageGerm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p m : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation M i := (real_norm_metric_space (hNX i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) m).
Local Notation spt i := (@current_support R h2 i (Full i) (hFull i) m).
Local Notation Loc i := (@is_locally_flat_current R h2 i m (Full i) (hFull i)).
Local Notation Flat := (@is_flat_current R h2 n m (Full n) (hFull n)).
Variable f : X n -> X p.
Hypothesis hF : @is_locally_metric_lipschitz R (M n) (M p) (Full n) f.
Local Notation hI := (fun (_ : X n) (_ : True) => (Logic.I : True)).
Local Notation Proper T := (@is_current_proper_on_support R h2 n p m
  (Full n) (hFull n) (Full p) T f hI).
Local Notation Image T hT hp := (@CurrentLipschitzPushforward.value R h2
  n p m (Full n) (Full p) (hFull n) (hFull p) f hI hF T hT hp).
Local Notation CompactImage T hT := (@CurrentFlatLipschitzPushforward.value
  R h2 n p m (Full n) (Full p) (hFull n) (hFull p) f hI hF T hT).

(** Source for [current_tangent_image_germ]: the compact cut in
    Federer 4.3.16, p. 457, computes the actual image on a target
    region whose inverse image lies within the agreement germ. *)
Lemma current_tangent_image_germ (T Q : C n) (hT : Loc n T) (hQ : Loc n Q)
    (hFlat : Flat Q) (hPT : Proper T) (hPQ : Proper Q)
    (W : set (M p)) :
  (forall x, spt n (T - Q) x -> ~ W (f x)) ->
  spt p (Image T hT hPT - CompactImage Q hFlat) `<=` ~` W.
Proof.
move=> hOff.
pose c := (-1 : R).
pose S := c *: Q + T.
have eS : S = T - Q by rewrite /S /c scaleN1r addrC.
have hS := @locally_flat_current_linear_combination R h2 n m (Full n)
  (hFull n) c Q T hQ hT.
have hPS := @current_proper_support_linear R h2 n p m (Full n) (hFull n)
  (Full p) f hI c Q T hPQ hPT.
pose P := Image S hS hPS.
have eP := @current_lipschitz_image_linear R h2 n p m (Full n) (Full p)
  (hFull n) (hFull p) f hI hF c Q T (Image Q hQ hPQ) (Image T hT hPT)
  P hQ hT hPQ hPT
  (@CurrentLipschitzPushforward.laws R h2 n p m (Full n) (Full p)
    (hFull n) (hFull p) f hI hF Q hQ hPQ)
  (@CurrentLipschitzPushforward.laws R h2 n p m (Full n) (Full p)
    (hFull n) (hFull p) f hI hF T hT hPT)
  (@CurrentLipschitzPushforward.laws R h2 n p m (Full n) (Full p)
    (hFull n) (hFull p) f hI hF S hS hPS).
rewrite /c scaleN1r addrC in eP.
rewrite (@current_lipschitz_pushforward_compact R h2 n p m
  (Full n) (Full p) (hFull n) (hFull p) f hI hF Q hQ hPQ hFlat) in eP.
rewrite -eP.
move=> y hy.
have [x hX <-] := @current_lipschitz_image_support R h2 n p m
  (Full n) (Full p) (hFull n) (hFull p) f hI hF S hS hPS P
  (@CurrentLipschitzPushforward.laws R h2 n p m (Full n) (Full p)
    (hFull n) (hFull p) f hI hF S hS hPS) y hy.
apply: hOff.
by rewrite -eS.
Qed.
End CurrentTangentImageGerm.

(** Source for [current_tangent_fundamental_locally_rectifiable]:
    the whole coordinate plane in Federer 4.3.16, p. 456, has
    actual compact rectifiable representatives from the ball cut. *)
Lemma current_tangent_fundamental_locally_rectifiable (R : realType)
    (h2 : (1 + 1 : R) != 0) m :
  let X := R_n R m in
  let NX := inner_norm (@euclidean_inner_productP R m) in
  let hFull := fun (x : X) (_ : True) =>
    @norm_full_domain_interior R X NX x in
  @is_locally_rectifiable_current R h2 m (@setT X) hFull m
    (@euclidean_fundamental_current R h2 m).
Proof.
move=> X NX hFull x _.
pose XT := real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R m)).
pose r := NX x + 1.
exists (@current_tangent_fundamental_ball_cut R h2 m r); split.
  exact: current_tangent_fundamental_ball_rectifiable.
move=> hBad.
have hOff := @current_tangent_fundamental_ball_germ R h2 m r x hBad.
apply: hOff.
change (is_true (mdist (0 : XT) x < r)).
rewrite real_norm_metric_distanceE sub0r inner_normN.
have hLt : NX x < r by rewrite /r -{1}[NX x]addr0 ltrD2l ltr01.
exact hLt.
Qed.
