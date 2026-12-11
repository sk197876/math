(** Federer (1969), 4.5.6, pp. 478–479. The canonical half-box
    boundary calculation of 4.1.31 remains the exact Hausdorff
    face action in an orthogonal coordinate frame. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormMetric RealNormUP NormDifferentialUP
  NormOpenDomainLaws
  NormRegularity NormBoundedLinearTopology HilbertFormCompactness
  EuclideanLebesgueDimensions EuclideanLinearMaps
  EuclideanLinearMeasureTransport
  OrthogonalMaps FiniteCoordinates
  ExteriorGrading ExteriorPowers FiniteExteriorPowers ExteriorMaps
  ExteriorMapScaling ExteriorDeterminant
  CurrentSpaces CurrentBoundary CurrentEvaluation CurrentEuclideanLinearSmooth
  CurrentOpenDensityActionUP CurrentOpenDensityActionScale CurrentProperSupport
  CurrentInvertibleMapProperSupport
  CurrentPushforwardSealed CurrentPushforwardBoundary
  OpenEuclideanCharacteristicCurrent
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureScaleIntegral
  MeasureAlmostUP RestrictedIntegralIdentity MeasureIntegralUniqueness
  HausdorffMeasure HausdorffIsometryMeasurability
  GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry GaussGreenLinearDensityImage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenOrthogonalHalfBox.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := (j.+1).
Local Notation X := (R_n R n).
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hInner).
Local Notation hNX := (inner_norm_real_norm hInner).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space hInner).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation H := (@hausdorff_measure R IT j).
Local Notation U := (@gauss_green_unit_cube R n).
Local Notation hU := (@gauss_green_unit_cube_interior R n).
Local Notation face := (@gauss_green_middle_face R j).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Variables q g : {linear X -> X}.
Hypothesis (hQ : is_orthogonal_map ip ip q) (hGQ : cancel q g) (hQG : cancel g
  q).
Local Notation qh := (hom_of_linear q).
Local Notation gh := (hom_of_linear g).
Local Notation V := [set y : XT | U (g y)].
Local Notation d := (@euclidean_det R n q).

(** Source for [gauss_green_rotated_unit_cube_interior]: the
    orthogonal image of the original cube is open, as used in
    the halfspace comparison in Federer 4.5.6. *)
Lemma gauss_green_rotated_unit_cube_interior x :
  V x -> norm_domain_interior NX V x.
Proof.
have hg : continuous (fun z : XT => (g z : XT)).
  exact: (@norm_bounded_linear_continuous R X X NX NX hNX hNX gh
    (@current_euclidean_linear_bounded R n n gh)).
have hV : @open XT V := (@continuousP XT XT (fun z : XT => (g z : XT))).1
  hg U (@gauss_green_unit_cube_open R n).
move=> hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX V x).2.
by move: hV; rewrite openE=> hV; exact: hV _ hx.
Qed.

Local Notation hV := gauss_green_rotated_unit_cube_interior.

(** Source for [gauss_green_rotated_box_image]:
    The orthogonal frame maps the original box into the rotated
    box, for the model boundary in Federer 4.5.6, p. 479. *)
Local Lemma gauss_green_rotated_box_image x : U x -> V (qh x).
Proof. by move=> hx; change (U (g (qh x))); rewrite hom_of_linearE hGQ. Qed.

Local Notation hF := gauss_green_rotated_box_image.
Local Notation hBack := (fun (x : X) (hx : V x) => hx).
Local Notation qc := (@current_euclidean_linear_smooth R n n qh U hU).
Local Notation CU m := (@current_space R h2 n U hU m).
Local Notation CV m := (@current_space R h2 n V hV m).
Local Notation bu := (@current_boundary R h2 n j U hU).
Local Notation bv := (@current_boundary R h2 n j V hV).
Local Notation proper m T := (@is_current_proper_on_support R h2 n n m U hU V T
  qh hF).
Local Notation push m T hP := (@CurrentPushforward.value R h2 n n m U V hU hV T
  qh hF qc hP).

(** Source for [gauss_green_rotated_box_proper]:
    The inverse orthogonal frame gives support properness of the
    box map used for the model boundary in Federer 4.5.6, p. 479. *)
Local Lemma gauss_green_rotated_box_proper m (T : CU m) : proper m T.
Proof.
apply: (@current_invertible_map_proper_on_support R h2 n n m U V hU T qh gh hF).
- by move=> y hy; exact hy.
- by move=> x _; rewrite !hom_of_linearE hGQ.
- by move=> y _; rewrite !hom_of_linearE hQG.
apply: (@norm_class_zeroP R X X NX NX hNX hNX V gh).1.
exact: (@current_euclidean_linear_smooth R n n gh V hV 0%N).
Qed.

(** Source for [gauss_green_rotated_face_measure]:
    The orthogonal frame carries Hausdorff measure on the middle
    face to its restriction to the rotated face, as needed for
    the tangent model in Federer 4.5.6, p. 479. *)
Local Lemma gauss_green_rotated_face_measure :
  measure_pushforward qh (measure_restrict H face) = measure_restrict H (q @`
    face).
Proof.
have hDist (x y : IT) : mdist (q x : IT) (q y) = mdist x y.
  by rewrite !inner_metric_distanceE -linearB (orthogonal_map_norm hInner hInner
    hQ).
have hH := @hausdorff_bijective_isometry_pushforward R IT IT q g hGQ hQG hDist
  j.
apply: funext=> B; rewrite /measure_pushforward /measure_restrict.
have e : face `&` (qh @^-1` B) = q @^-1` ((q @` face) `&` B).
  apply/seteqP; split=> x.
  - by move=> [hx hxB]; split; first by exists x.
  move=> [[y hy hEq] hxB]; split; last exact hxB.
  by rewrite -(can_inj hGQ hEq).
rewrite e.
exact: (congr1 (fun mu => mu ((q @` face) `&` B)) hH).
Qed.

Variable A : set IT.
Hypothesis (hA : measure_measurable Leb A) (hAU : A `<=` U).
Local Notation T := (@open_euclidean_characteristic_current R h2 n U hU A hA).
Local Notation M := (q @` A).

(** Source for [gauss_green_rotated_box_measurable]: Lebesgue
    measurability is preserved by the orthogonal frame used in
    the halfspace argument of Federer 4.5.6. *)
Lemma gauss_green_rotated_box_measurable : measure_measurable Leb M.
Proof. exact: (@euclidean_linear_image_measurable R n q A (can_inj hGQ) hA).
  Qed.

Local Notation hM := gauss_green_rotated_box_measurable.
Local Notation S := (@open_euclidean_characteristic_current R h2 n V hV M hM).

(** Source for [gauss_green_rotated_char_action]:
    The orthogonal image of the characteristic current has the
    frame determinant as its orientation factor, for the model
    boundary in Federer 4.5.6, p. 479. *)
Local Lemma gauss_green_rotated_char_action :
  push n T (@gauss_green_rotated_box_proper n T) = d *: S.
Proof.
have hm := euclidean_lebesgue_is_measure R n.
have hmu := measure_restrict_is_measure hm A.
have hUFull : measure_almost_everywhere (measure_restrict Leb A) U.
  rewrite /measure_almost_everywhere /measure_restrict.
  have -> : A `&` ~` U = set0.
    apply/seteqP; split=> x.
    - move=> [hx hn]; exact (hn (@hAU x hx)).
    by move=> [].
  exact: measure_empty hm.
have hIntegral : @is_open_current_density_action R h2 n n U hU
    (measure_restrict Leb A) (fun _ => top) T.
  move=> phi.
  exact: (restricted_integral_zero_extension_iff hm _ _ hA).2
    (@open_euclidean_characteristic_current_action R h2 n U hU A hA phi).
have hAction := @gauss_green_linear_density_image R h2 n n U V hU hV
  qh gh hGQ hF hBack T (measure_restrict Leb A) top
    (@gauss_green_rotated_box_proper n T)
  hmu hUFull hIntegral.
have eLeb : measure_pushforward qh (measure_restrict Leb A) = measure_restrict
  Leb M.
  change (measure_pushforward q (measure_restrict Leb A) = measure_restrict Leb
    M).
  rewrite (@euclidean_linear_restricted_pushforward R n q A (can_inj hGQ))
    (euclidean_orthogonal_det hQ) invr1.
  by apply: funext=> B; rewrite /measure_scale mul1e.
have eTop : exterior_power_map (hom_as_linear qh) n top = d *: top.
  have eQ : hom_as_linear qh =1 q by move=> x; rewrite hom_as_linearE
    hom_of_linearE.
  rewrite (@exterior_power_map_ext R X X (hom_as_linear qh) q eQ n top).
  exact: (@detE R (euclidean_two_nonzero R) n X
    (@coordinate_basis R n) (@coordinate_basisP R n) q top).
rewrite eLeb eTop in hAction.
have hS : @is_open_current_density_action R h2 n n V hV
    (measure_restrict Leb M) (fun _ => top) S.
  move=> phi.
  exact: (restricted_integral_zero_extension_iff hm _ _ hM).2
    (@open_euclidean_characteristic_current_action R h2 n V hV M hM phi).
have hScaled := @open_current_density_scale_action R h2 n n V hV
  (measure_restrict Leb M) (measure_restrict_is_measure hm M) (fun _ =>
    top) S d hS.
apply: (@current_values_extensional R h2 n n V hV)=> phi.
exact: EFin_inj (measure_integral_unique (hAction phi) (hScaled phi)).
Qed.

(** Source for [gauss_green_rotated_half_box_boundary]: the
    original Eulerian boundary of either rotated half-box has
    the expected face density. The determinant accounts for
    the full-dimensional characteristic orientation. *)
Theorem gauss_green_rotated_half_box_boundary (v : exterior_power X j) :
  @is_open_current_density_action R h2 n j U hU
    (measure_restrict H face) (fun _ => v) (bu T) ->
  @is_open_current_density_action R h2 n j V hV
    (measure_restrict H (q @` face)) (fun _ => d *: exterior_power_map q j v)
      (bv S).
Proof.
move=> hFace.
have hH := @hausdorff_measure_is_measure R IT j.
have hmu := measure_restrict_is_measure hH face.
have hFull : measure_almost_everywhere (measure_restrict H face) U.
  rewrite /measure_almost_everywhere /measure_restrict.
  have -> : face `&` ~` U = set0.
    apply/seteqP; split=> x.
    - move=> [hx hn]; exact (hn hx.1).
    by move=> [].
  exact: measure_empty hH.
pose hP := @gauss_green_rotated_box_proper n T.
pose hP' := @current_pushforward_boundary_proper R h2 n n j U V hU T qh hF hP.
have hPush := @gauss_green_linear_density_image R h2 n j U V hU hV
  qh gh hGQ hF hBack (bu T) (measure_restrict H face) v hP' hmu hFull hFace.
rewrite gauss_green_rotated_face_measure in hPush.
have e := @current_pushforward_boundary R h2 n n j U V hU hV T qh hF qc hP.
rewrite gauss_green_rotated_char_action linearZ in e.
rewrite -e in hPush.
have eQ : hom_as_linear qh =1 q by move=> x; rewrite hom_as_linearE
  hom_of_linearE.
rewrite (@exterior_power_map_ext R X X (hom_as_linear qh) q eQ j v) in hPush.
change (@is_open_current_density_action R h2 n j V hV
  (measure_restrict H (q @` face)) (fun _ => exterior_power_map q j v) (d *: bv
    S)) in hPush.
have hScale := @open_current_density_scale_action R h2 n j V hV
  (measure_restrict H (q @` face)) (measure_restrict_is_measure hH (q @` face))
  (fun _ => exterior_power_map q j v) (d *: bv S) d hPush.
have eD : d * d = 1.
  have h := euclidean_orthogonal_det hQ.
  case: (leP 0 d)=> hd.
  - have en : d = 1 by move: h; rewrite (ger0_norm hd).
    by rewrite en mul1r.
  have en : -d = 1 by move: h; rewrite (ltr0_norm hd).
  have ed := congr1 (fun t : R => -t) en.
  by rewrite /= opprK in ed; rewrite ed mulrNN mul1r.
by rewrite scalerA eD scale1r in hScale.
Qed.
End GaussGreenOrthogonalHalfBox.
