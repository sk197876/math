(** Federer (1969), 4.3.16, pp. 456–457. A proper locally
    Lipschitzian map with the stated radial lower bound sends an
    oriented tangent cone to its differential image. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  LipschitzUP LipschitzBasic ProperMapUP CurrentSpaces CurrentLipschitzPushforwardSealed
  CurrentLipschitzPushforwardBasic FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentLocalClasses
  CurrentTangentRescaling CurrentTangentRescalingMap CurrentTangentChartScaling CurrentDilation
  CurrentOrientedCone CurrentTangentSequence CurrentTangentRescaledLocalBounds
  CurrentTangentProperRescaledMaps CurrentTangentRescaleOrigin CurrentTangentProperScaleImages
  CurrentTangentProperRescaledImageLimit LocalFlatCurrentProperImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentProperDifferentiable.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n p d : nat.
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
Local Notation DomainProper i j f hF := (@current_whole_proper_domain R i j f hF).
Local Notation WholeProper i j f hF Q := (@local_flat_proper_on_support R h2 i j
  (Full i) (Full j) (hFull i) f (Range i) (DomainProper i j f hF) d Q).
Local Notation Img i j f hf hF Q hQ := (@CurrentLipschitzPushforward.value R h2 i j d
  (Full i) (Full j) (hFull i) (hFull j) f (Range i) hf Q hQ (WholeProper i j f hF Q)).
Local Notation Rescale i b r hr Q := (@current_tangent_rescale R h2 i d b r hr Q).
Local Notation toLocal hQ := (locally_integral_flat_current_is_locally_flat hQ).
Local Notation Cone i := (@is_oriented_current_cone R h2 i d).
Local Notation Tangent i := (@is_oriented_tangent_cone R h2 i d).

Local Lemma current_tangent_proper_image_integral_class i j (f : X i -> X j)
    (hf : Lip i j f) (hF : @is_proper_map (T i) (T j) f)
    (Q : C i) (hQ : LocalIF i Q) :
  LocalIF j (Img i j f hf hF Q (toLocal hQ)).
Proof.
exact: (@local_flat_image_integral_class R h2 i j (Full i) (Full j) (hFull i) (hFull j)
  f (Range i) hf (DomainProper i j f hF) d Q hQ).
Qed.

Local Lemma current_tangent_rescaled_proper_image (f : X n -> X p)
    (hf : Lip n p f) (hF : @is_proper_map (T n) (T p) f)
    (b : X n) r (hr : 0 < r) (S : C n) (hS : LocalIF n S) :
  let g := @current_tangent_chart_rescale R n p f b r in
  let hg := @current_tangent_rescaled_map_local R n p f hf b r hr in
  let hG := @current_tangent_rescaled_map_proper R n p f b r hF hr in
  let hRescale := @current_tangent_rescale_integral_flat R h2 d n b r hr S hS in
  Rescale p (f b) r hr (Img n p f hf hF S (toLocal hS)) =
  Img n p g hg hG (Rescale n b r hr S) (toLocal hRescale).
Proof.
move=> g hg hG hRescale.
pose a x := r*:(x-b).
pose c y := r*:(y-f b).
pose ha := @current_tangent_rescale_map_local R n b r hr.
pose hc := @current_tangent_rescale_map_local R p (f b) r hr.
pose hA := @current_tangent_rescale_map_whole_proper R n b r hr.
pose hC := @current_tangent_rescale_map_whole_proper R p (f b) r hr.
pose A := Img n n a ha hA S (toLocal hS).
pose B := Img n p f hf hF S (toLocal hS).
have hAI := @current_tangent_proper_image_integral_class n n a ha hA S hS.
have hBI := @current_tangent_proper_image_integral_class n p f hf hF S hS.
have eA : Rescale n b r hr S = A := @current_tangent_rescale_lipschitz_image R h2 d n b r hr S (toLocal hS).
have eC x : c (f x)=g (a x).
  by rewrite /c /g /current_tangent_chart_rescale /a scalerA mulVf ?gt_eqF // scale1r [b+_]addrC subrK.
rewrite (@current_tangent_rescale_lipschitz_image R h2 d p (f b) r hr B (toLocal hBI)).
rewrite (@current_tangent_proper_image_square R h2 d n p f g a c hf hg ha hc hF hG hA hC
  S (toLocal hS) (toLocal hBI) (toLocal hAI) eC).
exact: (@current_lipschitz_pushforward_congruence R h2 n p d (Full n) (Full p) (hFull n) (hFull p)
  g (Range n) hg A _ (toLocal hAI) (toLocal hRescale) (WholeProper n p g hG A)
  (WholeProper n p g hG (Rescale n b r hr S)) (esym eA)).
Qed.

Local Lemma current_tangent_linear_image_cone (D : Hom (X n) (X p))
    (hD : @is_proper_map (T n) (T p) D) (Q : C n) (hQ : LocalIF n Q) :
  Cone n Q ->
  let hd := metric_lipschitz_is_local (metric_lipschitz_of_bound
    (@current_tangent_differential_global_bound R n p D)) in
  Cone p (Img n p D hd hD Q (toLocal hQ)).
Proof.
move=> hCone hd r hr.
pose a x := r*:(x-(0:X n)).
pose c y := r*:(y-(0:X p)).
pose ha := @current_tangent_rescale_map_local R n 0 r hr.
pose hc := @current_tangent_rescale_map_local R p 0 r hr.
pose hA := @current_tangent_rescale_map_whole_proper R n 0 r hr.
pose hC := @current_tangent_rescale_map_whole_proper R p 0 r hr.
pose A := Img n n a ha hA Q (toLocal hQ).
pose B := Img n p D hd hD Q (toLocal hQ).
have hAI := @current_tangent_proper_image_integral_class n n a ha hA Q hQ.
have hBI := @current_tangent_proper_image_integral_class n p D hd hD Q hQ.
have eA : A = Q.
  transitivity (Rescale n 0 r hr Q).
    exact: esym (@current_tangent_rescale_lipschitz_image R h2 d n 0 r hr Q (toLocal hQ)).
  by rewrite current_tangent_rescale_at_zero hCone.
have eC x : c (D x) = D (a x).
  rewrite /a /c !subr0.
  change (r *: hom_as_linear D x = hom_as_linear D (r*:x)).
  by rewrite linearZ.
rewrite -(@current_tangent_rescale_at_zero R h2 d p r hr B).
rewrite (@current_tangent_rescale_lipschitz_image R h2 d p 0 r hr B (toLocal hBI)).
rewrite (@current_tangent_proper_image_square R h2 d n p D D a c hd hd ha hc hD hD hA hC
  Q (toLocal hQ) (toLocal hBI) (toLocal hAI) eC).
exact: (@current_lipschitz_pushforward_congruence R h2 n p d (Full n) (Full p) (hFull n) (hFull p)
  D (Range n) hd A Q (toLocal hAI) (toLocal hQ) (WholeProper n p D hD A)
  (WholeProper n p D hD Q) eA).
Qed.

(** Source for [federer_4_3_16_differentiable_image]: the final
    tangent-image assertion of Federer 4.3.16, pp. 456–457.
    The sequence of positive rescalings is the sequence of the
    given tangent cone. The limit is the actual proper image by D. *)
Theorem federer_4_3_16_differentiable_image
    (f : X n -> X p) (hf : Lip n p f) (hF : @is_proper_map (T n) (T p) f)
    (b : X n) (D : Hom (X n) (X p))
    (hDiff : has_norm_differential (N n) (N p) (Full n) f b D)
    alpha beta (hA : 0 < alpha) (hB : 0 < beta)
    (hLow : forall x, N p (f x-f b) <= beta -> alpha*N n (x-b) <= N p (f x-f b))
    (S Q : C n) (hS : LocalIF n S) (hQ : LocalIF n Q) :
  let hd := metric_lipschitz_is_local (metric_lipschitz_of_bound
    (@current_tangent_differential_global_bound R n p D)) in
  let hD := @current_tangent_differential_whole_proper R n p f b D hDiff alpha beta hA hB hLow in
  Tangent n S b Q ->
  Tangent p (Img n p f hf hF S (toLocal hS)) (f b) (Img n p D hd hD Q (toLocal hQ)).
Proof.
move=> hd hD [_ [_ [hCone [r [hr [hEscape hLimit]]]]]].
split; first exact: current_tangent_proper_image_integral_class.
split; first exact: current_tangent_proper_image_integral_class.
split; first exact: current_tangent_linear_image_cone hCone.
exists r,hr; split=> //.
pose hR j := @current_tangent_rescale_integral_flat R h2 d n b (r j) (hr j) S hS.
have hL := @current_tangent_proper_rescaled_image_limit R h2 n p d f b D hf hF hDiff
  alpha beta hA hB hLow r hr hEscape (fun j => Rescale n b (r j) (hr j) S) Q
  (fun j => toLocal (hR j)) hQ (toLocal hQ) hLimit.
have e : (fun j => Rescale p (f b) (r j) (hr j) (Img n p f hf hF S (toLocal hS))) =
    (fun j => Img n p (@current_tangent_chart_rescale R n p f b (r j))
      (@current_tangent_rescaled_map_local R n p f hf b (r j) (hr j))
      (@current_tangent_rescaled_map_proper R n p f b (r j) hF (hr j))
      (Rescale n b (r j) (hr j) S) (toLocal (hR j))).
  apply: funext=> j.
  have h := @current_tangent_rescaled_proper_image f hf hF b (r j) (hr j) S hS.
  cbn beta zeta in h.
  exact h.
rewrite e.
exact hL.
Qed.
End CurrentTangentProperDifferentiable.
