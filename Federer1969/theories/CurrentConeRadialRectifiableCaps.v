(** Federer (1969), 4.3.14, p. 454. The rectifiable finite caps
    give the original locally rectifiable germ at each point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity InnerNorm
  HilbertFormCompactness UnitSphereSpace EuclideanDistributionMeasureContext InnerMetric
  CurrentSpaces CurrentWholeSupportClosed CurrentDomainTransport
  CurrentCartesianDomain CurrentCartesianProductSealed CurrentAmbientCartesianProduct
  CurrentHomotopyUP CurrentHomotopyDomain CurrentHomotopyTimeSegment SliceTimeProducts
  EuclideanOneCoordinate EuclideanCartesianMap CurrentSegmentMapUP OrientedSegmentCurrentUP
  OrientedSegmentCurrentSealed ScalarSegmentCoordinateValues
  CurrentPushforwardSealed CurrentPushforwardDataIndependence CurrentFlatSmoothPushforward
  CurrentLipschitzCompactImage
  FlatCurrentsUP IntegralCurrentClassesUP RectifiableCurrentPushforward RectifiableCurrentBasic
  AdmissibleDeformationIntervalProductRectifiable AdmissibleDeformationChainRectifiableReduction
  DeformationTheoremDilation MapSliceSmoothLimit
  CurrentConeRadialProduct CurrentConeRadialTimeCap CurrentConeRadialCaps CurrentConeRadialCapScaling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialRectifiableCaps.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X p := (R_n R p).
Local Notation N p := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hN p := (inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation XT p := (real_norm_metric_space (hN p)).
Local Notation U p := (@setT (X p)).
Local Notation hU p := (fun (x : X p) (_ : True) => norm_full_domain_interior (N p) x).
Local Notation C p j := (@current_space R h2 p (U p) (hU p) j).
Local Notation spt p j := (@current_support R h2 p (U p) (hU p) j).
Local Notation m := (1+n)%N.
Local Notation d := (1+k)%N.
Local Notation H := (@current_cone_radial_map R n).
Local Notation hH := (@current_cone_radial_map_smooth R n).
Local Notation im := (fun (_ : X m) (_ : True) => (Logic.I : True)).
Local Notation S := [set x : XT n | N n x = 1].
Local Notation Rect p j := (@is_rectifiable_current R h2 p (U p) (hU p) j).
Local Notation LRect p j := (@is_locally_rectifiable_current R h2 p (U p) (hU p) j).
Local Notation P Q := (@current_ambient_cartesian_product R h2 1 n 1 k
  (@current_cone_time_cap R h2 1) Q).
Local Notation Cap Q hQ r hr := (@current_cone_radial_cap R h2 n k Q hQ r hr).
Local Notation Full Q hQ := (@current_cone_radial_product R h2 n k Q hQ).

Variable Q : C n k.
Hypothesis hQ : spt n k Q `<=` S.

(** Federer (1969), 1.7.1, p. 28, compactness of the sphere, and
    4.1.7, p. 358, the closed support of the unit-sphere current
    used in 4.3.14, pp. 452–454. *)
Lemma current_cone_radial_sphere_support_compact :
  @compact (XT n) (spt n k Q).
Proof.
pose IT := inner_metric_space (@euclidean_inner_productP R n).
have h := @continuous_compact IT (XT n) (fun x : IT => (x : XT n)) _
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R n)) (@euclidean_unit_sphere_compact R n).
have eS : (fun x : IT => (x : XT n)) @` (@euclidean_unit_sphere_set R n) = S.
  apply/seteqP; split=> x; first by move=> [y hy <-].
  by move=> hx; exists x.
rewrite eS in h.
exact: (@subclosed_compact (XT n) _ S (@current_whole_support_closed R h2 n k (hU n) Q) h hQ).
Qed.

Local Lemma current_cone_domain_rectifiable j
    (A B : set (X m)) (hA : forall x, A x -> norm_domain_interior (N m) A x)
    (hB : forall x, B x -> norm_domain_interior (N m) B x)
    (e : A=B) (T : @current_space R h2 m A hA j) :
  @is_rectifiable_current R h2 m A hA j T ->
  @is_rectifiable_current R h2 m B hB j (@current_domain_transport R h2 m A hA B e hB j T).
Proof.
subst B.
have eProof : hB=hA := Prop_irrelevance _ _.
by subst hB; rewrite current_domain_transport_refl.
Qed.

(** Federer (1969), 4.1.8, p. 362, 4.1.24, pp. 380–381, and
    4.1.28(3), p. 385. The positive time interval times a rectifiable
    current is rectifiable. Its original smooth radial image is the
    unit cap of 4.3.14, p. 454, using 4.1.14, pp. 370–371. *)
Lemma current_cone_rectifiable_unit_cap :
  Rect n k Q -> Rect n d (Cap Q hQ 1 (@ltr01 R)).
Proof.
move=> hR.
pose hI := slice_time_full_interval R.
pose hTime := @current_homotopy_time_domain_open R setT hI.
have hLaw := @current_time_product_rectifiable_law_holds R h2 n setT hI (U n) (hU n) k Q hR.
have hRP : Rect m d (P Q).
  rewrite /current_ambient_cartesian_product.
  apply: current_cone_domain_rectifiable.
  pose E := @euclidean_one_embed R.
  suff hSame (hA : forall x, U 1 x -> norm_domain_interior (N 1) (U 1) x)
      (hS : @is_current_segment_domain R 1 (U 1) (E 0) (E 1)) :
      @is_rectifiable_current R h2 m
        (@euclidean_cartesian_set R 1 n (U 1) (U n))
        (@current_cartesian_domain_open R 1 n (U 1) (U n) hA (hU n)) d
        (@CartesianCurrentProduct.value R h2 1 n 1 k (U 1) (U n) hA (hU n)
          (@OrientedSegmentCurrent.value R h2 1 (U 1) hA (E 0) (E 1) hS) Q) ->
      @is_rectifiable_current R h2 m
        (@euclidean_cartesian_set R 1 n (U 1) (U n))
        (@current_cartesian_domain_open R 1 n (U 1) (U n) (hU 1) (hU n)) d
        (@CartesianCurrentProduct.value R h2 1 n 1 k (U 1) (U n) (hU 1) (hU n)
          (@current_cone_time_cap R h2 1) Q).
    exact: (hSame hTime (@current_homotopy_time_segment_domain R setT hI) hLaw).
  have eA : hA = hU 1 := Prop_irrelevance _ _.
  have eS : hS = @scalar_segment_full_domain R 0 1 := Prop_irrelevance _ _.
  by subst hA; subst hS.
have [K hK] := hRP.
pose hFlatK := @rectifiable_current_flat_supported R h2 m d (U m) (hU m) K (P Q) hK.
pose hFlat : @is_flat_current R h2 m d (U m) (hU m) (P Q) := ex_intro _ K hFlatK.
pose hLip := @map_slice_smooth_local_lipschitz R m n (U m) H hH.
have hRectImage := @rectifiable_current_lipschitz_pushforward R h2 m n d
  (U m) (U n) (hU m) (hU n) H im hLip K (P Q) hFlat hK.
pose hProper := @current_cone_radial_cartesian_proper R h2 n k
  (@current_cone_time_cap R h2 1) Q
  (@current_cone_time_cap_nonnegative R h2 1 (@ltr01 R)) hQ.
have ePush := @current_flat_lipschitz_pushforward_smooth R h2 m n d
  (U m) (U n) (hU m) (hU n) H im hLip (P Q) hFlat hH hProper.
have eCap : @CurrentPushforward.value R h2 m n d (U m) (U n) (hU m) (hU n)
    (P Q) H im hH hProper = Cap Q hQ 1 (@ltr01 R).
  exact: current_pushforward_data_independent.
rewrite eCap in ePush.
rewrite ePush in hRectImage.
exists (@current_lipschitz_compact_image R m n (U m) (U n) (hU m) H im hLip K).
exact hRectImage.
Qed.

(** Federer (1969), 4.3.14, p. 454, and the local class of
    4.1.24, p. 381. For [r>|x|] the finite cap is a rectifiable
    representative in the germ of the ray image at [x]. *)
Lemma current_cone_radial_product_locally_rectifiable :
  Rect n d (Cap Q hQ 1 (@ltr01 R)) -> LRect n d (Full Q hQ).
Proof.
move=> hUnit x _.
pose r := N n x + 1.
have hN1 : 1 <= r by rewrite /r lerDr inner_norm_nonnegative.
have hr : 0<r := lt_le_trans ltr01 hN1.
have hxr : N n x < r by rewrite /r ltrDl ltr01.
exists (Cap Q hQ r hr); split.
- rewrite (@current_cone_radial_cap_scale R h2 n k Q current_cone_radial_sphere_support_compact
    hQ r hr).
  exact (@deformation_dilation_rectifiable R h2 n r hr d (Cap Q hQ 1 (@ltr01 R)) hUnit).
move=> hx.
have h : r <= N n x := @current_cone_radial_cap_tail_support R h2 n k Q hQ r hr x hx.
by rewrite leNgt hxr in h.
Qed.
End CurrentConeRadialRectifiableCaps.
