(** Federer (1969), 4.3.16, pp. 456–457. Proper images commute
    with the actual affine recentering and dilation when the
    corresponding maps form a commuting square. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  LipschitzUP MetricLocalLipschitzComposition ProperMapUP ProperMapComposition
  CurrentSpaces CurrentProperOnContainingSet CurrentLipschitzPushforwardSealed
  CurrentLipschitzPushforwardBasic CurrentLipschitzPushforwardSmooth CurrentPushforwardDataIndependence
  CurrentLipschitzPushforwardExtensional
  CurrentEvaluation CurrentTranslations CurrentDilation EuclideanAdditiveGroup SmoothTestSpaces
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentLocalClasses
  CurrentTangentRescaling CurrentTangentRescalingMap CurrentTangentLipschitzComposition
  CurrentTangentProperRescaledMaps LocalFlatCurrentProperImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentProperScaleImages.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable d : nat.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation T i := (real_norm_metric_space (hN i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) d).
Local Notation LocalIF i := (@is_locally_integral_flat_current R h2 i (Full i) (hFull i) d).
Local Notation LocalFlat i := (@is_locally_flat_current R h2 i d (Full i) (hFull i)).
Local Notation Lip i j := (@is_locally_metric_lipschitz R (T i) (T j) (Full i)).
Local Notation Range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation WholeProper i j f hF Q := (@local_flat_proper_on_support R h2 i j
  (Full i) (Full j) (hFull i) f (Range i) (@current_whole_proper_domain R i j f hF) d Q).
Local Notation Img i j f hf hF Q hQ := (@CurrentLipschitzPushforward.value R h2 i j d
  (Full i) (Full j) (hFull i) (hFull j) f (Range i) hf Q hQ (WholeProper i j f hF Q)).
Local Notation Rescale i b r hr Q := (@current_tangent_rescale R h2 i d b r hr Q).

(** Source for [current_tangent_rescale_lipschitz_image]: the
    original rescaling of Federer 4.3.16, p. 456, is the proper
    Lipschitz image by x mapped to r(x-b), by 4.1.14, p. 371. *)
Lemma current_tangent_rescale_lipschitz_image n (b : X n) r (hr : 0 < r)
    (Q : C n) (hQ : LocalFlat n Q) :
  Rescale n b r hr Q = Img n n (fun x => r*:(x-b))
    (@current_tangent_rescale_map_local R n b r hr)
    (@current_tangent_rescale_map_whole_proper R n b r hr) Q hQ.
Proof.
pose a (x : X n) := r*:(x-b).
pose hA := @current_tangent_rescale_map_whole_proper R n b r hr.
rewrite (@current_tangent_rescale_proper_image R n b r hr h2 d Q).
rewrite (@current_lipschitz_pushforward_smooth R h2 n n d (Full n) (Full n) (hFull n) (hFull n)
  a (Range n) (@current_tangent_rescale_map_local R n b r hr)
  (@current_tangent_rescale_map_smooth R n b r) Q hQ (WholeProper n n a hA Q)).
exact: current_pushforward_data_independent.
Qed.

(** Source for [current_tangent_rescale_integral_flat]: the
    locally integral-flat class contains the affine rescalings
    in the definition in Federer 4.3.16, p. 456. *)
Lemma current_tangent_rescale_integral_flat n (b : X n) r (hr : 0 < r) (Q : C n) :
  LocalIF n Q -> LocalIF n (Rescale n b r hr Q).
Proof.
move=> hQ.
pose a (x : X n) := r*:(x-b).
pose hA := @current_tangent_rescale_map_whole_proper R n b r hr.
pose hl := @current_tangent_rescale_map_local R n b r hr.
rewrite (@current_tangent_rescale_lipschitz_image n b r hr Q
  (locally_integral_flat_current_is_locally_flat hQ)).
exact: (@local_flat_image_integral_class R h2 n n (Full n) (Full n) (hFull n) (hFull n)
  a (Range n) hl (@current_whole_proper_domain R n n a hA) d Q hQ).
Qed.

(** Source for [current_tangent_proper_image_square]: the proper
    image composition of Federer 4.1.14, p. 371, applied to
    the maps in the equality on pp. 456–457 of 4.3.16. *)
Lemma current_tangent_proper_image_square n p
    (f g : X n -> X p) (a : X n -> X n) (c : X p -> X p)
    (hf : Lip n p f) (hg : Lip n p g) (ha : Lip n n a) (hc : Lip p p c)
    (hF : @is_proper_map (T n) (T p) f) (hG : @is_proper_map (T n) (T p) g)
    (hA : @is_proper_map (T n) (T n) a) (hC : @is_proper_map (T p) (T p) c)
    (Q : C n) (hQ : LocalFlat n Q)
    (hFQ : LocalFlat p (Img n p f hf hF Q hQ)) (hAQ : LocalFlat n (Img n n a ha hA Q hQ)) :
  (forall x, c (f x) = g (a x)) ->
  Img p p c hc hC (Img n p f hf hF Q hQ) hFQ =
  Img n p g hg hG (Img n n a ha hA Q hQ) hAQ.
Proof.
move=> hEq.
pose U x := c (f x).
pose V x := g (a x).
have hU := @metric_local_lipschitz_composition R (T n) (T p) (T p)
  (Full n) (Full p) f c (Range n) hf hc.
have hV := @metric_local_lipschitz_composition R (T n) (T n) (T p)
  (Full n) (Full n) a g (Range n) ha hg.
have hPU := @proper_map_composition (T n) (T p) (T p) f c hF hC.
have hPV := @proper_map_composition (T n) (T n) (T p) a g hA hG.
rewrite (@current_tangent_lipschitz_compose R h2 n p p d Q f c hf hc hU hQ
  (WholeProper n p f hF Q) (WholeProper n p U hPU Q) hFQ
    (WholeProper p p c hC (Img n p f hf hF Q hQ))).
rewrite (@current_tangent_lipschitz_compose R h2 n n p d Q a g ha hg hV hQ
  (WholeProper n n a hA Q) (WholeProper n p V hPV Q) hAQ
    (WholeProper n p g hG (Img n n a ha hA Q hQ))).
exact: (@current_lipschitz_pushforward_domain_agreement R h2 n p d
  (Full n) (Full p) (hFull n) (hFull p) U V (Range n) (Range n) hU hV
  (fun x _ => hEq x) Q hQ (WholeProper n p U hPU Q) (WholeProper n p V hPV Q)).
Qed.
End CurrentTangentProperScaleImages.
