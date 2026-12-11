(** Federer (1969), 4.1.24, pp. 380-381, with 4.1.8, pp. 361-362,
    4.1.11, p. 365, 4.1.14, pp. 370-371, and 4.1.22, p. 379: the
    oriented time segment [0,1] of a current homotopy is an integral
    polyhedral one-simplex with index the closed band [0,1], hence
    rectifiable.  For a point b of an open W in R^n, [0,1] x delta_b
    is the image of [0,1] under the smooth Lipschitz inclusion
    [x |-> (x,b)], so it is rectifiable with index [0,1] x K for every
    compact K in W containing b.  This supports the rectifiability
    of the homotopy formula terms in Federer 4.2.2, p. 398. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormClassOneUP NormRegularity
  NormLocalLipschitzScalarProduct InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanCartesianMap
  EuclideanCartesianSwap EuclideanCartesianSwapLinear InnerConvex ConvexHull
  LipschitzUP SmoothCompactSet CurrentSpaces CurrentDirac
  CurrentDegreeTransport CurrentDegreeTransportIdentity CurrentCartesianDomain
  CurrentCartesianProductSealed CurrentCartesianPointInclusion
  CurrentCompactElementaryPushforwards CurrentCompactPushforwardAlgebra
  CurrentCompactRightPointProduct CurrentSegmentMapUP
  OrientedSegmentCurrentSealed OrientedSegmentOpenRestriction
  OrientedSimplexCurrentSealed OrientedSimplexCurrentLowDegrees
  ScalarSegmentCoordinateValues CurrentHomotopyUP CurrentHomotopyDomain
  CurrentHomotopyTimeSegment CurrentCompactTimeCylinder
  CurrentFlatTimeCylinder PolyhedralCurrentGenerators PolyhedralCurrentAlgebra
  FlatCurrentsUP CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed
  CurrentCompactLipschitzPushforwardSmooth RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentWitnesses
  RectifiableCurrentPushforward IntegralCurrentMonotone.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationTimeProductZeroPoint.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable A:set R.
Hypothesis hA:@is_homotopy_parameter_interval R A.
Local Notation X1 := (R_n R 1%N).
Local Notation N1 := (inner_norm (@euclidean_inner_productP R 1%N)).
Local Notation hN1 := (inner_norm_real_norm (@euclidean_inner_productP R 1%N)).
Local Notation hFull := (fun (x:X1) (_:True)=>
  @norm_full_domain_interior R X1 N1 x).
Local Notation project := (@euclidean_one_project R).
Local Notation embed := (@euclidean_one_embed R).
Local Notation AT := (@current_homotopy_time_domain R A).
Local Notation hAT := (@current_homotopy_time_domain_open R A hA).
Local Notation S0 := (@current_homotopy_time_segment R A hA h2).
Local Notation band := (@current_closed_time_band_index R A hA).

(** Source for [current_homotopy_time_segment_vertices]: the two
    ordered vertices 0 and 1 of the one-simplex [0,1], Federer
    4.1.11, p. 365. *)
Definition current_homotopy_time_segment_vertices (i:'I_2):X1:=
  if val i==0%N then embed 0 else embed 1.

(** Source for [current_homotopy_unit_band_convex]: the closed band
    {t : 0 <= t <= 1} is convex, as required of the vertex hull in
    the definition of P_(m,K), Federer 4.1.22, p. 379. *)
Lemma current_homotopy_unit_band_convex:
  @is_inner_convex R X1 (smooth_compact_carrier band).
Proof.
move=>x y /andP[hx0 hx1] /andP[hy0 hy1] t ht0 ht1.
change (0<=project ((1-t)*:x+t*:y)<=1).
rewrite /euclidean_one_project !ffunE /=.
change (0<=(1-t)*project x+t*project y<=1).
by apply/andP;split;nra.
Qed.

(** Source for [current_homotopy_time_segment_simplex]: the segment
    [0,1] in the time domain is the oriented one-simplex with
    vertices 0 and 1, viewed on that domain, Federer 4.1.11,
    p. 365, and 4.1.22, p. 379. *)
Lemma current_homotopy_time_segment_simplex:
  @open_oriented_simplex_current R h2 1%N 1%N AT hAT
    current_homotopy_time_segment_vertices=S0.
Proof.
rewrite /open_oriented_simplex_current.
rewrite (@oriented_simplex_current_segment R h2 1%N
  current_homotopy_time_segment_vertices (@scalar_segment_full_domain R 0 1)).
exact:(oriented_segment_open_restriction h2 hFull hAT (fun _ _=>Logic.I)
  (@scalar_segment_full_domain R 0 1)
  (current_homotopy_time_segment_domain hA)).
Qed.

(** Source for [current_homotopy_time_segment_polyhedral]: the
    segment [0,1] belongs to P_(1,K)(A) with K the closed band
    [0,1], Federer 4.1.22, p. 379. *)
Theorem current_homotopy_time_segment_polyhedral:
  @integral_polyhedral_current_class R h2 1%N 1%N AT hAT band S0.
Proof.
rewrite -current_homotopy_time_segment_simplex.
apply:integral_polyhedral_current_generator.
apply:convex_hull_least;last exact:current_homotopy_unit_band_convex.
move=>x [i <-];rewrite /current_homotopy_time_segment_vertices.
by case:ifP=>_;apply/andP;rewrite euclidean_one_embedK ?lexx ?ler01.
Qed.

(** Source for [current_homotopy_time_segment_rectifiable]: the
    segment [0,1] belongs to R_(1,K)(A) with K the closed band
    [0,1], by the inclusion of P_(m,K) in R_(m,K), Federer 4.1.24,
    pp. 380-381. *)
Theorem current_homotopy_time_segment_rectifiable:
  @is_rectifiable_current_supported_in R h2 1%N 1%N AT hAT band S0.
Proof.
apply:integral_polyhedral_current_rectifiable_supported.
exact:current_homotopy_time_segment_polyhedral.
Qed.

Variable n:nat.
Variable W:set (R_n R n).
Hypothesis hW:forall y,W y->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) W y.
Local Notation AW := (@euclidean_cartesian_set R 1%N n AT W).
Local Notation hAW := (@current_cartesian_domain_open R 1%N n AT W hAT hW).
Local Notation NZ := (inner_norm_real_norm
  (@euclidean_inner_productP R (1+n)%N)).
Variable b:R_n R n.
Hypothesis hb:W b.
Local Notation g := (@current_cartesian_right_point_inclusion R 1%N n b).
Local Notation gImage := (@current_cartesian_right_point_image R 1%N n
  AT W b hb).
Local Notation gSmooth := (@current_cartesian_right_point_smooth R 1%N n
  AT W hAT hW b hb).

(** Source for [current_homotopy_right_point_split]: the inclusion
    [x |-> (x,b)] used for [0,1] x delta_b in Federer 4.1.8, p. 362,
    has first block x and second block b. *)
Lemma current_homotopy_right_point_split x:
  @euclidean_block_split R 1%N n (g x)=(x,b).
Proof.
rewrite /current_cartesian_right_point_inclusion /=.
change (@euclidean_block_split R 1%N n (@euclidean_block_join R 1%N n
  ((@euclidean_block_split R n 1%N (@current_cartesian_point_inclusion R n 1%N
    b x)).2,
   (@euclidean_block_split R n 1%N (@current_cartesian_point_inclusion R n 1%N
    b x)).1))=(x,b)).
by rewrite euclidean_block_joinK /current_cartesian_point_inclusion
  euclidean_block_joinK.
Qed.

(** Source for [current_homotopy_right_point_local]: the inclusion
    [x |-> (x,b)] is locally Lipschitz, by its smoothness, Federer
    4.1.14, p. 371, and 3.1.11, p. 215. *)
Lemma current_homotopy_right_point_local:
  @is_locally_metric_lipschitz R (real_norm_metric_space hN1)
    (real_norm_metric_space NZ) AT g.
Proof.
apply:norm_class_one_locally_metric_lipschitz.
exact:((norm_class_firstP hN1 NZ AT g).1 (gSmooth 1%N)).
Qed.

Variable K:smooth_compact_set
  (inner_norm_real_norm (@euclidean_inner_productP R n)) W.
Hypothesis hbK:smooth_compact_carrier K b.
Local Notation cylinder := (@current_compact_time_cylinder R n A W hA K).
Local Notation Point := (@dirac_current R h2 n W hW b).

(** Source for [current_homotopy_time_point_product_rectifiable]:
    [0,1] x delta_b belongs to R_(1,L)(A x W) with L = [0,1] x K,
    Federer 4.1.24, p. 380: by 4.1.8, p. 362, the product is the
    image of [0,1] under [x |-> (x,b)], and Lipschitz images of
    R_(1,[0,1]) lie in R_(1,g([0,1])), with g([0,1]) in L. *)
Theorem current_homotopy_time_point_product_rectifiable:
  @is_rectifiable_current_supported_in R h2 (1+n)%N 1%N AW hAW cylinder
    (@CartesianCurrentProduct.value R h2 1%N n 1%N 0%N AT W hAT hW S0 Point).
Proof.
have hRect:=current_homotopy_time_segment_rectifiable.
have hFlatK:=@rectifiable_current_flat_supported R h2 1%N 1%N AT hAT band S0
  hRect.
pose hFlat:@is_flat_current R h2 1%N 1%N AT hAT S0:=ex_intro _ band hFlatK.
pose gLocal:=current_homotopy_right_point_local.
have hPush:=@rectifiable_current_lipschitz_pushforward R h2 1%N (1+n)%N 1%N
  AT AW hAT hAW g gImage gLocal band S0 hFlat hRect.
have hPoint:=(@CurrentFlatLipschitzPushforward.laws R h2 1%N (1+n)%N 1%N
  AT AW hAT hAW g gImage gLocal S0 hFlat).2 band hFlatK.
have hSmooth:=@current_compact_lipschitz_image_smooth R h2 1%N (1+n)%N 1%N
  AT AW hAT hAW g gImage gLocal band S0 hFlatK gSmooth _ hPoint.
pose hCompact:=@flat_supported_current_compact R h2 1%N 1%N AT hAT band S0
  hFlatK.
have hProduct:=@current_compact_right_point_product R h2 1%N n 1%N AT W hAT
  hW b hb S0 hCompact.
rewrite current_degree_transport_identity in hProduct.
rewrite hProduct -hSmooth.
apply:(rectifiable_current_compact_monotone _ hPush)=>z.
rewrite current_lipschitz_compact_image_carrier=>-[x hx <-].
have hSplit:=current_homotopy_right_point_split x.
split.
  change (0<=project (@euclidean_block_split R 1%N n (g x)).1<=1).
  by rewrite hSplit.
change (smooth_compact_carrier K (@euclidean_block_split R 1%N n (g x)).2).
by rewrite hSplit.
Qed.
End AdmissibleDeformationTimeProductZeroPoint.
