(** Federer (1969), 4.3.14, p. 454. Dilation of the unit time
    interval commutes with the radial map after the spatial dilation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity InnerNorm
  HilbertFormCompactness EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanCartesianMap
  CurrentSpaces CurrentDomainTransport CurrentCartesianDomain CurrentCartesianCompactCurrents
  CurrentCartesianProductSealed CurrentCartesianProductPushforward CurrentCartesianMapClass CurrentCartesianMapPullback
  CurrentAmbientCartesianProduct CurrentJoinDomain CurrentJoinSourceCompact CurrentJoinSliceMapClass
  CurrentSegmentAffineMap CurrentSegmentAffinePushforward ScalarSegmentCoordinateValues ConvexMetricSegment
  CurrentDilation CurrentCompactMapProper CurrentCompactPushforwardAlgebra CurrentCompactPushforwardImages
  CurrentCompactMapDomainTransport CurrentJoinPointAmbientCone CurrentElementaryPushforwards
  CurrentPushforwardCongruence CurrentPushforwardDataIndependence SmoothFormPullbackComposition CurrentPushforwardSealed
  CurrentConeRadialProduct CurrentConeRadialTimeCap CurrentConeRadialCaps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialCapScaling.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation X p := (R_n R p).
Local Notation N p := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hN p := (inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation XT p := (real_norm_metric_space (hN p)).
Local Notation U p := (@setT (X p)).
Local Notation hU p := (fun (x : X p) (_ : True) => norm_full_domain_interior (N p) x).
Local Notation C p j := (@current_space R h2 p (U p) (hU p) j).
Local Notation spt p j := (@current_support R h2 p (U p) (hU p) j).
Local Notation Compact p j T := (@compact (XT p) (spt p j T)).
Local Notation im p := (fun (_ : X p) (_ : True) => (Logic.I : True)).
Local Notation DilMap p r := (@current_dilation_map R p r).
Local Notation DilSm p r := (@current_dilation_smooth R p r).
Local Notation Dil p j r hr T := (@current_dilation R h2 p j r hr T).
Local Notation Seg := (@current_cone_time_cap R h2).
Local Notation hSeg r := (@current_cone_time_cap_compact R h2 r).
Local Notation Push p q j f hImg hf T ht :=
  (@current_compact_map_pushforward R h2 p q (U p) (U q) (hU p) (hU q) f hImg hf j T ht).

(** Federer (1969), 4.1.11, p. 365, the affine segment identity,
    applied to the time coordinate of the cap in 4.3.14, p. 454. *)
Lemma current_cone_time_cap_scale r (hr : 0<r) :
  Dil 1 1 r hr (Seg 1) = Seg r.
Proof.
pose E := @euclidean_one_embed R.
pose A := @current_segment_affine_map R 1 (E 0) (E r).
pose hA := @current_segment_affine_map_smooth R 1 (E 0) (E r) (U 1) (hU 1).
pose S0 := @current_join_time_segment R h2.
pose h0 := @current_join_time_segment_compact R h2.
have hSegment := @current_segment_affine_pushforward R h2 1 (E 0) (E r)
  (@scalar_segment_full_domain R 0 r).
change (Push 1 1 1 A (im 1) hA S0 h0 = Seg r) in hSegment.
have eA x : U 1 x -> DilMap 1 r x = A x.
  move=> _.
  rewrite current_dilation_mapE /A current_segment_affine_map_values current_segment_affine_linear_values.
  change (r *: x = metric_segment_point (E 0) (E r) (euclidean_one_project x)).
  rewrite scalar_segment_parameter_value subr0 addr0.
  rewrite -{1}(euclidean_one_projectK x) /euclidean_one_embed.
  by apply/ffunP=> i; rewrite !ffunE.
have hEq := @current_compact_map_images_agree R h2 1 1 (U 1) (U 1) (hU 1) (hU 1)
  (DilMap 1 r) (@current_dilation_image R 1 r) (DilSm 1 r) 1 S0 h0
  A (im 1) hA h0 eA.
have eS := @current_compact_map_pushforward_congruence R h2 1 1 (U 1) (U 1) (hU 1) (hU 1)
  (DilMap 1 r) (@current_dilation_image R 1 r) (DilSm 1 r) 1 S0 (Seg 1) h0 (hSeg 1)
  (@current_cone_time_cap_one_segment R h2).
rewrite -(etrans (esym eS) (etrans hEq hSegment)).
exact: current_pushforward_data_independent.
Qed.

Variables n k : nat.
Local Notation m := (1+n)%N.
Local Notation d := (1+k)%N.
Local Notation H := (@current_cone_radial_map R n).
Local Notation hH := (@current_cone_radial_map_smooth R n).
Local Notation S := [set x : X n | N n x = 1].
Local Notation F r := (@euclidean_cartesian_map R 1 n 1 n (DilMap 1 r) (id : X n -> X n)).
Local Notation hId := (@current_join_slice_identity_smooth R n).
Local Notation hF r := (@current_cartesian_map_smooth R 1 n 1 n
  (DilMap 1 r) (id : X n -> X n) (DilSm 1 r) hId).
Local Notation AB := (@euclidean_cartesian_set R 1 n (U 1) (U n)).
Local Notation hAB := (@current_cartesian_domain_open R 1 n (U 1) (U n) (hU 1) (hU n)).
Local Notation Prod := (@current_ambient_cartesian_product R h2 1 n 1 k).
Local Notation Raw := (@CartesianCurrentProduct.value R h2 1 n 1 k (U 1) (U n) (hU 1) (hU n)).
Local Notation hProd P Q hP hQ := (@current_ambient_cartesian_product_compact R h2 1 n 1 k P Q hP hQ).

Variable Q : C n k.
Hypothesis hQc : Compact n k Q.
Hypothesis hQ : spt n k Q `<=` S.

(** Federer (1969), 4.1.11, pp. 365–366, the product pushforward
    law. For 4.3.14, p. 454, it is applied to [mu_r × id] and
    the compact product [[0,1] × Q]. *)
Local Lemma current_cone_radial_cap_product_scale r (hr : 0<r) :
  Push m m d (F r) (im m) (hF r) (Prod (Seg 1) Q) (hProd _ _ (hSeg 1) hQc) =
    Prod (Seg r) Q.
Proof.
pose f := DilMap 1 r.
pose g : X n -> X n := id.
pose hf := DilSm 1 r.
pose hfAB := @current_cartesian_factor_open_class R 1 1 (U 1) (hU 1) f hf.
pose hgAB := @current_cartesian_factor_open_class R n n (U n) (hU n) g hId.
pose P := Raw (Seg 1) Q.
pose hP := @current_cartesian_compact_currents R h2 1 n 1 k (U 1) (U n) (hU 1) (hU n)
  (Seg 1) Q (hSeg 1) hQc.
pose J z hz := @current_cartesian_map_domain_image R 1 n 1 n (U 1) (U n) (U 1) (U n)
  f g (im 1) (im n) z hz.
pose hJ := @current_cartesian_map_on_open_product_smooth R 1 n 1 n f g hf hId
  (U 1) (U n) (hU 1) (hU n).
pose PushRaw := @current_compact_map_pushforward R h2 m m AB AB hAB hAB (F r) J hJ d P hP.
pose PushTime := Push 1 1 1 f (im 1) hfAB (Seg 1) (hSeg 1).
pose PushSpace := Push n n k g (im n) hgAB Q hQc.
have hProduct := @current_cartesian_product_pushforward R h2 1 n 1 n
  (U 1) (U n) (U 1) (U n) (hU 1) (hU n) (hU 1) (hU n)
  f g hf hId (im 1) (im n) 1 k (Seg 1) Q (hSeg 1) hQc.
change (PushRaw = Raw PushTime PushSpace) in hProduct.
have hT : PushTime = Seg r.
  rewrite -(current_cone_time_cap_scale hr).
  exact: current_pushforward_data_independent.
have hX : PushSpace = Q.
  exact: (@current_compact_identity_pushforward R h2 n (U n) (hU n) k
    Q hQc (im n) hgAB (@current_compact_map_proper R h2 n n k (U n) (U n)
      (hU n) Q g (im n) (norm_class_continuous (hgAB 0%N)) hQc)).
pose e := @current_cartesian_full_domain R 1 n.
have hDom := @current_compact_map_domain_transport R h2 m m AB (U m) AB (U m)
  hAB (hU m) hAB (hU m) e e (F r) J (im m) hJ (hF r) d P hP
  (hProd _ _ (hSeg 1) hQc).
rewrite -/PushRaw hProduct hT hX in hDom.
exact: hDom.
Qed.

Local Lemma current_cone_radial_cap_compact_image r (hr : 0<r) :
  @current_cone_radial_cap R h2 n k Q hQ r hr =
    Push m n d H (im m) hH (Prod (Seg r) Q) (hProd _ _ (hSeg r) hQc).
Proof. exact: current_pushforward_data_independent. Qed.

(** Federer (1969), 4.3.14, p. 454. The two maps on the unit
    time product agree because [H(rt,x)=rH(t,x)]. Compose the
    original pushforwards using 4.1.7, p. 359. *)
Lemma current_cone_radial_cap_scale r (hr : 0<r) :
  @current_cone_radial_cap R h2 n k Q hQ r hr =
    Dil n d r hr (@current_cone_radial_cap R h2 n k Q hQ 1 (@ltr01 R)).
Proof.
pose A := Prod (Seg 1) Q.
pose hA := hProd (Seg 1) Q (hSeg 1) hQc.
pose P := Push m m d (F r) (im m) (hF r) A hA.
pose B := Push m n d H (im m) hH A hA.
pose hP := @current_compact_map_image_compact R h2 m m (U m) (U m)
  (hU m) (hU m) (F r) (im m) (hF r) d A hA.
pose hB := @current_compact_map_image_compact R h2 m n (U m) (U n)
  (hU m) (hU n) H (im m) hH d A hA.
pose XH := @current_compact_map_images_compose R h2 m m n (U m) (U m) (U n)
  (hU m) (hU m) (hU n) (F r) H (im m) (im m) (hF r) hH d A hA hP.
pose HX := @current_compact_map_images_compose R h2 m n n (U m) (U n) (U n)
  (hU m) (hU n) (hU n) H (DilMap n r) (im m) (im n) hH (DilSm n r) d A hA hB.
have eMap z : H (F r z) = DilMap n r (H z).
  rewrite !current_cone_radial_map_values /euclidean_cartesian_map euclidean_block_joinK
    !current_dilation_mapE /id scalerA.
  by rewrite /euclidean_one_project ffunE.
pose hFH := @current_smooth_composite_class R m m n (U m) (U m) (F r) H (im m) (hF r) hH.
pose hHF := @current_smooth_composite_class R m n n (U m) (U n) H (DilMap n r) (im m) hH (DilSm n r).
pose iFH := @current_smooth_composite_image R m m n (U m) (U m) (U n) (F r) H (im m) (im m).
pose iHF := @current_smooth_composite_image R m n n (U m) (U n) (U n) H (DilMap n r) (im m) (im n).
have ePf : Push m n d (fun z => H (F r z)) iFH hFH A hA =
    Push m n d (fun z => DilMap n r (H z)) iHF hHF A hA.
  apply: current_compact_map_images_agree=> z _; exact: eMap.
have hLeft := etrans (esym XH) (etrans ePf HX).
change (Push m n d H (im m) hH P hP =
  Push n n d (DilMap n r) (im n) (DilSm n r) B hB) in hLeft.
have eP : P = Prod (Seg r) Q := current_cone_radial_cap_product_scale hr.
rewrite !current_cone_radial_cap_compact_image.
have hL := @current_compact_map_pushforward_congruence R h2 m n (U m) (U n)
  (hU m) (hU n) H (im m) hH d P (Prod (Seg r) Q) hP (hProd _ _ (hSeg r) hQc) eP.
rewrite -hL hLeft.
exact: current_pushforward_data_independent.
Qed.
End CurrentConeRadialCapScaling.
