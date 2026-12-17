(** Federer (1969), 4.3.16, p. 456: translation of a
    blowup of a dilation-invariant current agrees with changing
    its scale by the corresponding displacement along the ray. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws NormRegularity EuclideanAdditiveGroup CurrentSpaces
  CurrentTranslations CurrentDilation CurrentPushforwardSealed
  SmoothFormPullbackComposition
  CurrentProperSupport CurrentProperSupportMapAgreement CurrentPushforwardDataIndependence
  CurrentOrientedCone CurrentTangentRescaling CurrentTangentRescalingMap
  CurrentTangentProperComposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentConeTranslation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation I := (fun (_ : X) (_ : True) => (Logic.I : True)).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Smooth := (norm_class_all_orders hN hN Full).
Local Notation Proper T f := (@is_current_proper_on_support R h2 n n m Full hFull Full T f I).
Local Notation Push T f hf hp := (@CurrentPushforward.value R h2 n n m Full Full hFull hFull T f I hf hp).
Local Notation Dil t ht T := (@current_dilation R h2 n m t ht T).
Local Notation Tr z T := (@current_translation_pushforward R h2 n m z T).
Local Notation sc z t ht T := (@current_tangent_rescale R h2 n m z t ht T).
Variable b : X.

(** Source for [current_tangent_conic_translation_algebra]: the
    equality of the two translated rescalings in the cylinder
    argument of Federer 4.3.16, p. 456. *)
Lemma current_tangent_conic_translation_algebra (T : C) r s
    (hr : 0 < r) (hs : 0 < s) :
  @is_oriented_current_cone R h2 n m T ->
  Tr ((r-s) *: b) (sc b r hr T) = sc b s hs T.
Proof.
move=> hCone.
pose u := (r-s) *: b.
pose tau := @euclidean_translation R n u.
pose Rmap x := r *: (x-b).
pose Smap x := s *: (x-b).
pose Dmap := @current_dilation_map R n (r/s).
have eMap : (fun x => tau (Rmap x)) = (fun x => Smap (Dmap x)).
  apply: funext=> x.
  rewrite /tau /euclidean_translation /Rmap /Smap /Dmap current_dilation_mapE /u.
  rewrite scalerBl !scalerBr scalerA [s * (r/s)]mulrC divfK ?gt_eqF //.
  rewrite addrACA [r *: b + r *: x]addrC [(- (s *: b)) + (- (r *: b))]addrC.
  by rewrite -[LHS]addrA [r *: b + _]addrA addrN add0r.
pose hR := @current_tangent_rescale_map_smooth R n b r.
pose hS := @current_tangent_rescale_map_smooth R n b s.
pose hD := @current_dilation_smooth R n (r/s).
pose hTau := @current_translation_smooth R n u.
pose hP := @current_tangent_rescale_map_proper R n b r hr h2 m T.
have hRatio : 0 < r/s := divr_gt0 hr hs.
have hpD : Proper T Dmap.
  have e := Prop_irrelevance (@current_dilation_image R n (r/s)) I.
  rewrite -e.
  exact: (@current_dilation_proper R h2 n m (r/s) hRatio T).
pose A := Push T Rmap hR hP.
pose E := Push T Dmap hD hpD.
have eA : sc b r hr T = A := @current_tangent_rescale_proper_image R n b r hr h2 m T.
have eE : Dil (r/s) hRatio T = E.
  exact: current_pushforward_data_independent.
have eT : E = T by rewrite -eE (hCone _ hRatio).
have hpS := @current_tangent_rescale_map_proper R n b s hs h2 m E.
have hpTau := @current_translation_proper R h2 n m u A.
have hRight : Smooth (fun x => Smap (Dmap x)) :=
  @current_smooth_composite_class R n n n Full Full Dmap Smap I hD hS.
have hRightP : Proper T (fun x => Smap (Dmap x)).
  (* The affine map on the other side is the scale r about
     the centre (s/r)b. *)
  pose z := (s/r) *: b.
  have hEq x : Full x -> r *: (x-z) = Smap (Dmap x).
    move=> _; rewrite /z /Smap /Dmap current_dilation_mapE !scalerBr !scalerA.
    by rewrite [r * (s/r)]mulrC [s * (r/s)]mulrC !divfK ?gt_eqF.
  exact: (@current_proper_support_map_agreement R h2 n n m Full Full hFull T
    (fun x => r*:(x-z)) (fun x => Smap (Dmap x)) I I hEq
    (@current_tangent_rescale_map_proper R n z r hr h2 m T)).
have hLeft : Smooth (fun x => tau (Rmap x)) by rewrite eMap.
have hpLeft : Proper T (fun x => tau (Rmap x)) by rewrite eMap.
have eLeft := @current_tangent_proper_compose R h2 n n n m T Rmap tau hR hTau
  hLeft hP hpLeft hpTau.
have eRight := @current_tangent_proper_compose R h2 n n n m T Dmap Smap hD hS
  hRight hpD hRightP hpS.
have eTau : Tr u A = Push A tau hTau hpTau.
  exact: current_pushforward_data_independent.
have eS : sc b s hs T = Push E Smap hS hpS.
  rewrite -eT (@current_tangent_rescale_proper_image R n b s hs h2 m E).
  exact: current_pushforward_data_independent.
rewrite eA eTau eS eLeft eRight.
clear eLeft eRight.
move: hLeft hpLeft; rewrite eMap=> hSL hPL.
exact: current_pushforward_data_independent.
Qed.
End CurrentTangentConeTranslation.
