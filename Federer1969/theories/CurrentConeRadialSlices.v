(** Federer (1969), 4.3.14, pp. 452–453. A compact rectifiable
    slice at one positive radius gives the original slice at every
    positive radius, by the rescaled-ball identity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness LipschitzUP LipschitzBasic MetricClosedBalls
  EuclideanNormClosedBalls EuclideanRadialDifferential EuclideanOneCoordinate
  EuclideanLebesgueDimensions ScalarAffineLebesgue LebesgueScalarMeasure
  FlatChainApproximationDecomposition MeasureUP MeasureAlmostUP MeasureAlmostBasic
  CurrentSpaces CurrentPushforwardSealed CurrentPushforwardMapAgreement CurrentDilation
  DeformationTheoremDilation FlatCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions IntegralCurrentLocalClasses
  MapSliceDefinition MapSliceExistence MapSliceLocalFlat
  SliceLocalFibreSupport SliceIntegralClasses SliceAffineSimilarity SliceScalarLocalAffine
  CurrentOrientedCone CurrentConeCompactGerm CurrentConeRadialSmooth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialSlices.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation U := (@setT X).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation spt d := (@current_support R h2 n U hU d).
Local Notation Loc d := (@is_locally_flat_current R h2 n d U hU).
Local Notation Rect d := (@is_rectifiable_current R h2 n U hU d).
Local Notation LRect d := (@is_locally_rectifiable_current R h2 n U hU d).
Local Notation E := (@euclidean_one_embed R).
Local Notation f := (@euclidean_radial_norm R n).
Local Notation m := (k+1)%N.
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (euclidean_lebesgue_is_measure R 1).
Local Notation dil d t ht := (@current_dilation R h2 n d t ht).

Local Notation radialLip := (@current_cone_radial_lipschitz R n).
Local Notation At T hT y Z := (@is_map_slice_local_at R h2 n 1 k U hU f
  radialLip T hT y Z).
Local Notation Sh T hT y := (@map_slice_local R h2 n 1 k U hU f
  radialLip T hT y).

(** Federer (1969), 4.3.14, p. 453, [f(mu_t x)=t f(x)]. *)
Lemma current_cone_radial_similarity (t : R) (ht : 0<t) x :
  f (@slice_affine_similarity R n t 0 x) = @slice_affine_similarity R 1 t 0 (f x).
Proof.
rewrite /slice_affine_similarity !addr0 /euclidean_radial_norm inner_normZ (gtr0_norm ht).
by apply/ffunP=> i; rewrite /euclidean_one_embed !ffunE.
Qed.

Local Lemma current_cone_dilation_affine d (S : C d) (t : R) (ht : 0<t) :
  @slice_affine_similarity_push R n t 0 h2 ht d S = dil d t ht S.
Proof.
rewrite /slice_affine_similarity_push /current_dilation.
apply: current_pushforward_map_agreement=> x _.
by rewrite /slice_affine_similarity current_dilation_mapE addr0.
Qed.

(** Federer (1969), 4.3.14, p. 453. Dividing the pullback of a
    target ball form by its volume rescales the radius. Uniqueness of
    the actual local slice is Federer 4.3.1, p. 437. *)
Lemma current_cone_radial_slice_scale (T : C m) (hT : Loc m T) :
  is_oriented_current_cone T -> forall (r t : R) (ht : 0<t) (Z : C k),
    At T hT (E r) Z -> At T hT (E (t*r)) (dil k t ht Z).
Proof.
move=> hC r t ht Z hAt.
have hPush : @slice_affine_similarity_push R n t 0 h2 ht m T = T.
  by rewrite current_cone_dilation_affine; exact: hC t ht.
have h := @slice_scalar_local_at_affine R h2 n k t t ht ht 0 0 f f
  radialLip radialLip
  (current_cone_radial_similarity ht) T hT T hT hPush (E r) Z hAt.
have eR : @slice_affine_similarity R 1 t 0 (E r) = E (t*r).
  by rewrite /slice_affine_similarity addr0; apply/ffunP=> i; rewrite /euclidean_one_embed !ffunE.
by rewrite eR current_cone_dilation_affine in h.
Qed.

Local Lemma current_cone_scalar_almost (P : set Y) :
  measure_almost_everywhere Leb P ->
  measure_almost_everywhere (@lebesgue_scalar_measure R) (E @^-1` P).
Proof.
rewrite /measure_almost_everywhere=> hP.
rewrite -scalar_lebesgue_embedding_volume.
have e : E @` (~` (E @^-1` P)) = ~` P.
  apply/seteqP; split=> y.
  - by move=> [t ht <-].
  move=> hy; exists (euclidean_one_project y); last exact: euclidean_one_projectK.
  change (~ P (E (euclidean_one_project y))).
  by rewrite euclidean_one_projectK.
by rewrite e.
Qed.

(** Federer (1969), 4.3.14, p. 452. Use the actual compact-current
    rectifiability law in 4.3.6, p. 443, on one representative of
    the locally rectifiable cone near the closed ball of radius two.
    The fibre restriction and local existence are both 4.3.1, p. 437. *)
Lemma current_cone_radial_slice_seed (T : C m) (hR : LRect m T) (hT : Loc m T) :
  exists r : R, exists Q : C k, 0<r /\ Rect k Q /\ At T hT (E r) Q.
Proof.
pose K := @metric_closed_ball R XT 0 2.
have hK : compact K := @euclidean_norm_closed_ball_compact R n 0 2.
have [S [hS hOff]] := @current_locally_rectifiable_compact_agreement R h2 n m hU T K hR hK.
have hFS := (rectifiable_current_is_flat_finite_mass hS).1.
have hLS : Loc m S := locally_integral_flat_current_is_locally_flat
  (locally_rectifiable_current_is_integral_flat (global_rectifiable_current_is_local hS)).
pose A (y : Y) := @map_slice R h2 n 1 k U hU f radialLip S hFS y.
have hAt := @federer_4_3_1_slice_locally_flat R h2 n 1 k U hU f
  radialLip T hT.
have [_ hSR _] := @federer_4_3_6 R h2 n 1 U hU f radialLip k S hFS.
have hSX := @map_slice_exists_almost R h2 n 1 k U hU f radialLip S hFS.
have hGood := current_cone_scalar_almost (measure_almost_everywhere_and hLeb hAt
  (measure_almost_everywhere_and hLeb (hSR hS) hSX)).
have hOneTwo : (1 < (2%:R : R))%R by rewrite ltr1n.
have [r [hr h2r [[hTr _] [hRect hAtS]]]] := @flat_chain_approximation_ae_point R _ 1 2
  hGood hOneTwo.
pose Q := A (E r).
have hQ : At S hLS (E r) Q := (@federer_4_3_1_slice_locally_flat_agreement R h2 n 1 k
  U hU f radialLip S hFS hLS (E r) Q hAtS).1.
have hFibre : f @^-1` [set E r] `<=` ~` spt m (T-S).
  move=> x hx; apply: hOff.
  rewrite /K euclidean_norm_closed_ballE.
  change (NX (x-(0 : X)) <= (2 : R)).
  rewrite subr0.
  have hEq : E (NX x) = E r := hx.
  have eN := congr1 (@euclidean_one_project R) hEq.
  by rewrite !euclidean_one_embedK in eN; rewrite eN; exact: ltW h2r.
have eQ := @slice_local_fibre_agreement R h2 n 1 k f radialLip
  T S hT hLS (E r) (Sh T hT (E r)) Q hFibre hTr hQ.
exists r,Q; split; first exact: (lt_trans ltr01 hr).
split; first exact hRect.
by rewrite -eQ.
Qed.

(** Federer (1969), 4.3.14, pp. 452–453. The unit slice is the
    actual compact rectifiable slice. Every positive slice is its
    actual positive image. The compact image law for rectifiable
    currents is Federer 4.1.24, pp. 380–381. *)
Theorem current_cone_radial_slices (T : C m) (hR : LRect m T) (hT : Loc m T) :
  is_oriented_current_cone T ->
  exists Q : C k, Rect k Q /\ At T hT (E 1) Q /\
    spt k Q `<=` [set x | NX x = 1] /\
    forall (t : R) (ht : 0<t), Rect k (dil k t ht Q) /\ At T hT (E t) (dil k t ht Q).
Proof.
move=> hC.
have [r [S [hr [hSR hS]]]] := @current_cone_radial_slice_seed T hR hT.
have hi : 0<r^-1 by rewrite invr_gt0.
pose Q := dil k r^-1 hi S.
have hRect : Rect k Q := deformation_dilation_rectifiable hi hSR.
have hQ : At T hT (E 1) Q.
  have h := @current_cone_radial_slice_scale T hT hC r r^-1 hi S hS.
  by rewrite mulVf ?(gt_eqF hr) in h.
exists Q; split; first exact hRect.
split; first exact hQ.
split.
- move=> x hx.
  have [he _] := @slice_local_fibre_support R h2 n 1 k f radialLip
    T hT (E 1) Q hQ x hx.
  have h := congr1 (@euclidean_one_project R) he.
  by rewrite /euclidean_radial_norm !euclidean_one_embedK in h.
move=> t ht.
split; first exact (@deformation_dilation_rectifiable R h2 n t ht k Q hRect).
have h := @current_cone_radial_slice_scale T hT hC 1 t ht Q hQ.
by rewrite mulr1 in h.
Qed.
End CurrentConeRadialSlices.
