(** Federer (1969), 5.2.4, p. 538, the affine contraction in the
    penultimate line of the Taylor remainder estimate. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm AffineDilation ProjectedVolumeDilation
  EuclideanLebesgueDimensions MeasureUP MeasurePushforward MeasureScaleIntegral
  ExtendedRealOrderTopology MeasureSubsetIntegral ScaledSubsetIntegralTransport
  PartialFunctionUP PartialFunctionPrecomposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SobolevBallDilation.
Variable R : realType.
Variable m : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation normX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation L := (@euclidean_lebesgue_measure R m).

(** Source for [sobolev_ball_dilation_image]: supporting calculation for
    Federer 5.2.4, p. 538. A positive contraction about the centre
    sends the open ball onto the ball with scaled radius. *)
Lemma sobolev_ball_dilation_image (b : X) (r t : R) :
  0 < t ->
  (@affine_dilation R (R_n R m) b t) @` [set x : X | normX (x-b) < r] =
    [set x : X | normX (x-b) < t*r].
Proof.
move=> ht.
have ht0 : t != 0 := lt0r_neq0 ht.
have hDiff (x : X) :
    @affine_dilation R (R_n R m) b t x - b = t *: (x-b).
  rewrite /affine_dilation scalerBl scale1r scalerBr -!addrA.
  by rewrite [b + (- (t *: b) + _)]addrCA [b + (t *: x + -b)]addrCA subrr addr0 addrC.
have hNorm (x : X) : normX (@affine_dilation R (R_n R m) b t x-b) =
    t*normX (x-b).
  by rewrite hDiff inner_normZ (ger0_norm (ltW ht)).
apply/seteqP; split.
- move=> y [x hx <-].
  by rewrite /= hNorm ltr_pM2l.
- move=> y hy.
  exists (@affine_dilation R (R_n R m) b t^-1 y); last first.
    exact: (@affine_dilation_inverse R (R_n R m) b y t ht0).
  have hEq : normX (y-b) =
      t * normX (@affine_dilation R (R_n R m) b t^-1 y-b).
    by rewrite -{1}(@affine_dilation_inverse R (R_n R m) b y t ht0) hNorm.
  by move: hy; rewrite /= hEq ltr_pM2l //.
Qed.

(** Source for [sobolev_ball_dilation_integral]: Federer 5.2.4, p. 538,
    supporting change of variables in the squared norm of the top
    differential. For an arbitrary integrable function on the image
    ball, composition with the dilation multiplies its integral
    by the inverse m-th power of the scale. *)
Lemma sobolev_ball_dilation_integral (b : X) (r t : R)
    (f : partial_function X (extended_real_line R)) (a : \bar R) :
  0 < t ->
  is_measure_subset_integral L [set x : X | normX (x-b) < t*r] f a ->
  is_measure_subset_integral L [set x : X | normX (x-b) < r]
    (partial_function_precompose (@affine_dilation R (R_n R m) b t) f)
    (((t^+m)^-1)%:E * a)%E.
Proof.
move=> ht hi.
pose F := @affine_dilation R (R_n R m) b t.
pose G := @affine_dilation R (R_n R m) b t^-1.
have ht0 : t != 0 := lt0r_neq0 ht.
have hFG : cancel F G.
  move=> x; rewrite /G /F affine_dilation_compose mulVf //.
  exact: affine_dilation_one.
have hGF : cancel G F.
  move=> x; exact: affine_dilation_inverse ht0.
have hInj := can_inj hFG.
have htInv : 0 < t^-1 by rewrite invr_gt0.
have hc : 0 < (t^+m)^-1 by rewrite invr_gt0 exprn_gt0.
have hPre (A : set X) : F @^-1` A = G @` A.
  apply/seteqP; split.
  - move=> x hx; exists (F x)=> //; by rewrite hFG.
  - move=> x [y hy <-]; change (A (F (G y))); by rewrite hGF.
have hPush : measure_pushforward F L = measure_scale (t^+m)^-1 L.
  apply: funext=> A; rewrite /measure_pushforward /measure_scale hPre /G.
  by rewrite euclidean_affine_dilation_volume
    (ger0_norm (ltW htInv)) exprVn.
have hPull := @scaled_subset_integral_transport R X X L L
  (euclidean_lebesgue_is_measure R m) (euclidean_lebesgue_is_measure R m)
  F ((t^+m)^-1) [set x : X | normX (x-b) < t*r] f a hInj
  hc hPush hi.
rewrite -(sobolev_ball_dilation_image b r ht) in hPull.
have hCancel (A : set X) : F @^-1` (F @` A) = A.
  apply/seteqP; split.
  - move=> x [y hy he]; by rewrite -(hInj _ _ he).
  - by move=> x hx; exists x.
by rewrite hCancel in hPull.
Qed.
End SobolevBallDilation.
