(** Federer (1969), 4.3.14, p. 454. A rectifiable cap of a
    sphere-supported distribution extends to the oriented radial cone. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology num_normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity InnerNorm
  HilbertFormCompactness MetricClosedBalls EuclideanNormClosedBalls
  EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanCartesianMap RealMetricBackground
  HalflineCurrentSupport ScalarOrientedSegmentInterval EuclideanCharacteristicRestriction
  FlatBoxRigidityBoundaryMass CurrentSpaces CurrentDomain CurrentDilation CurrentWholeSupportClosed
  CurrentAmbientCartesianProduct CurrentAmbientCartesianSupport CurrentPushforwardSupport CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentOpenCarriedRestriction CurrentMeasurableRestriction CurrentSlicesUP
  CurrentIntegrationCriterion CurrentCompactElementaryPushforwards CurrentDirac CurrentJoinSealed
  LocallyRectifiableCurrentRepresentation IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  CurrentFiniteMassRepresentation
  MeasureUP MeasureBasic MeasureAlmostBasic TopologicalBorel IsotropyGroupTopology
  NormalisedCurrentSealed CurrentOrientedCone CurrentConeRadialProduct CurrentConeRadialTimeCap
  CurrentConeRadialCaps CurrentConeRadialCapScaling CurrentConeRadialRectifiableCaps
  CurrentConeRadialFixed CurrentConeRadialSphereCut.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialExtension.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X p := (R_n R p).
Local Notation N p := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hN p := (inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation XT p := (real_norm_metric_space (hN p)).
Local Notation U p := (@setT (X p)).
Local Notation hU p := (fun (x : X p) (_ : True) => norm_full_domain_interior (N p) x).
Local Notation UT := (current_domain R n (U n)).
Local Notation C p j := (@current_space R h2 p (U p) (hU p) j).
Local Notation spt p j := (@current_support R h2 p (U p) (hU p) j).
Local Notation m := (1+n)%N.
Local Notation d := (1+k)%N.
Local Notation S := [set x : XT n | N n x = 1].
Local Notation B := [set x : XT n | N n x < 1].
Local Notation Cut := [set x : UT | B (set_val x)].
Local Notation H := (@current_cone_radial_map R n).
Local Notation hH := (@current_cone_radial_map_smooth R n).
Local Notation im := (fun (_ : X m) (_ : True) => (Logic.I : True)).
Local Notation Prod := (@current_ambient_cartesian_product R h2 1 n 1 k).
Local Notation time := (@euclidean_one_project R).
Local Notation Seg := (@current_cone_time_cap R h2).
Local Notation BRep := (@is_integration_representable_current R h2 n d (U n) (hU n)).
Local Notation Gamma T hT := (@CurrentOpenAmbientVariation.value R h2 n d (U n) (hU n) T hT).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 n d (U n) (hU n) T hT).
Local Notation Point := (@dirac_current R h2 n (U n) (hU n) 0).
Local Notation hPoint := (@current_compact_dirac_support R h2 n (U n) (hU n) 0 Logic.I).

Local Lemma current_cone_time_cap_upper (r : R) (hr : 0<r) :
  spt 1 1 (Seg r) `<=` [set y : X 1 | time y <= r].
Proof.
rewrite /current_cone_time_cap (@scalar_oriented_segment_interval_restriction R h2 0 r hr)
  /euclidean_fundamental_restricted_current.
apply: flat_box_restriction_support_closed.
- exact: (@continuous_closedP (XT 1) (real_line_metric R) time).1
    (@halfline_support_coordinate_continuous R) _ (@closed_le R r).
move=> z hz.
have hI : ((time (set_val z)) \in `]0,r[)%R := hz.
move: hI; rewrite in_itv /= => /andP [_ h]; exact: ltW h.
Qed.

Variable Q : C n k.
Hypothesis hQ : spt n k Q `<=` S.
Local Notation Cap r hr := (@current_cone_radial_cap R h2 n k Q hQ r hr).
Local Notation T := (@current_cone_radial_product R h2 n k Q hQ).

(** Federer (1969), 4.3.14, p. 454. The cap comes from
    [0<=t<=r] and the unit sphere; its supporting image under
    [h(t,x)=tx] lies in the closed ball of radius [r]. *)
Lemma current_cone_radial_cap_closed_ball_support (r : R) (hr : 0<r) :
  spt n d (Cap r hr) `<=` [set x : XT n | N n x <= r].
Proof.
pose hProper := @current_cone_radial_cartesian_proper R h2 n k (Seg r) Q
  (@current_cone_time_cap_nonnegative R h2 r hr) hQ.
move=> x hx.
have [z hz e] := @current_pushforward_support_image R h2 m n d (U m) (U n) (hU m) (hU n)
  (Prod (Seg r) Q) H im hH hProper x hx.
rewrite current_ambient_cartesian_support in hz.
pose v := @euclidean_block_split R 1 n z.
have [hv hw] : spt 1 1 (Seg r) v.1 /\ spt n k Q v.2 := hz.
have hv0 := @current_cone_time_cap_nonnegative R h2 r hr v.1 hv.
have hvR := @current_cone_time_cap_upper r hr v.1 hv.
have hSphere : N n v.2 = 1 := @hQ _ hw.
change (N n x <= r).
rewrite -e current_cone_radial_map_values inner_normZ.
by change (`|time v.1| * N n v.2 <= r); rewrite (ger0_norm hv0) hSphere mulr1.
Qed.

Local Lemma current_cone_unit_open_ball : @open (XT n) B.
Proof.
have eB : B = [set x : XT n | mdist (0 : XT n) x < 1].
  apply: funext=> x; apply: propext.
  by change (N n x < 1 <-> mdist (0 : XT n) x < 1);
    rewrite real_norm_metric_distanceE sub0r inner_normN.
by rewrite eB; apply: metric_open_ball_open.
Qed.

Local Lemma current_cone_radial_open_cut_measurable (P : C n d) (hP : BRep P) :
  measure_measurable (mu P hP) Cut.
Proof.
apply: (@current_slice_borel_set_measurable R h2 n (U n) (hU n) d P hP Cut).
apply: open_borel_set.
exact: (@continuousP UT (XT n) set_val).1 (@set_type_val_continuous (XT n) (U n))
  B current_cone_unit_open_ball.
Qed.

(** Federer (1969), 4.3.14, p. 454. The cap is carried by the
    open unit ball since its sphere is variation-null. On that
    ball the ray and cap agree by the tail support; the original
    restriction is the cap, using the local restriction law of
    4.1.7, pp. 356–358. *)
Lemma current_cone_radial_product_open_unit_cut
    (hRect : @is_rectifiable_current R h2 n (U n) (hU n) d (Cap 1 (@ltr01 R)))
    (hT : BRep T) :
  @current_measurable_restriction R h2 n d (U n) (hU n) T hT Cut
    (current_cone_radial_open_cut_measurable hT) = Cap 1 (@ltr01 R).
Proof.
pose P := Cap 1 (@ltr01 R).
pose hP := current_finite_mass_representation (rectifiable_current_is_flat_finite_mass hRect).2.
have hCarried : Gamma P hP (~` B)=0%E.
  pose V := [set x : XT n | 1 < N n x].
  have eB : (~` B) = S `|` V.
    apply/seteqP; split=> x.
    - move=> hx; have h : 1 <= N n x by rewrite leNgt; exact/negP.
      move: h; rewrite le_eqVlt=> /orP [/eqP e|h]; [left | by right].
      exact: esym e.
    move=> [h|h].
    + rewrite /B /= h; by rewrite ltxx.
    by move=> hx; have hBad := lt_trans h hx; rewrite ltxx in hBad.
  have hm := @current_open_ambient_variation_measure R h2 n d (U n) (hU n) P hP.
  have hNull := @current_cone_radial_unit_cap_sphere_null R h2 n k Q hQ
    (@current_cone_radial_sphere_support_compact R h2 n k Q hQ) hRect hP.
  have hOut : Gamma P hP V = 0%E.
    apply: (@measure_null_subset R (XT n) _ hm _ (~` spt n d P)).
    - move=> x hx hs.
      have h : N n x <= 1 := @current_cone_radial_cap_closed_ball_support 1 (@ltr01 R) x hs.
      by move: hx; rewrite /V /= ltNge h.
    exact: (@current_open_ambient_variation_carried R h2 n d (U n) (hU n) P hP).
  exact: (etrans (congr1 (Gamma P hP) eB) (measure_null_union hm hNull hOut)).
apply: (@current_open_carried_restriction R h2 n d (U n) B (hU n) current_cone_unit_open_ball
  T P hT hP (current_cone_radial_open_cut_measurable hT)) hCarried.
move=> x hx; split; first by [].
move=> hx'.
have h : 1 <= N n x := @current_cone_radial_cap_tail_support R h2 n k Q hQ 1 (@ltr01 R) x hx.
by rewrite leNgt hx' in h.
Qed.

(** Federer (1969), 4.3.14, p. 454. The hypothesis on the
    original join [0×Q] is exactly rectifiability of the unit
    interval image. The infinite radial image extends that join,
    is locally rectifiable, and is fixed by all positive dilations. *)
Theorem federer_4_3_14_radial_extension :
  let hQc := @current_cone_radial_sphere_support_compact R h2 n k Q hQ in
  @is_rectifiable_current R h2 n (U n) (hU n) d
    (@CurrentJoin.value R h2 n 0%N k Point Q hPoint hQc) ->
  exists hT : BRep T,
    [/\ @is_locally_rectifiable_current R h2 n (U n) (hU n) d T,
      is_oriented_current_cone T &
      @current_measurable_restriction R h2 n d (U n) (hU n) T hT Cut
        (current_cone_radial_open_cut_measurable hT) =
        @CurrentJoin.value R h2 n 0%N k Point Q hPoint hQc].
Proof.
move=> hQc hRect.
have eJoin := @current_cone_radial_unit_cap_join R h2 n k Q hQ hQc.
have hCap : @is_rectifiable_current R h2 n (U n) (hU n) d (Cap 1 (@ltr01 R)).
  by rewrite eJoin.
have hLocal := @current_cone_radial_product_locally_rectifiable R h2 n k Q hQ hCap.
pose hT := @locally_rectifiable_current_representable R h2 n d (U n) (hU n) T hLocal.
exists hT; split; first exact hLocal.
- exact: (@current_cone_radial_product_fixed R h2 n k Q hQ hQc).
rewrite -eJoin.
exact: (current_cone_radial_product_open_unit_cut hCap hT).
Qed.
End CurrentConeRadialExtension.
