(** Federer (1969), 4.3.16, pp. 456–457. A closed coordinate
    ball cuts the whole plane model to a rectifiable current.
    Its boundary lies on the sphere and its germ in the open ball
    is the unchanged Euclidean fundamental current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness FiniteCoordinates FiniteNormEquivalence
  MetricClosedBalls CoveringFamilyUP MetricBallBoundary
  CurrentSpaces CurrentBoundary CurrentSupportGeometry
  CurrentSupportAgreement CurrentCharacteristicBoundarySupport
  EuclideanFundamentalCurrent EuclideanCharacteristicCurrent
  EuclideanCharacteristicRestriction
  EuclideanCharacteristicLocalNullAgreement EuclideanRestrictedCompactSupport
  OpenEuclideanCharacteristicCurrent CurrentOpenRestrictionIdentity
  BoundedCharacteristicRectifiable EuclideanLebesgueDimensions
  SmoothCompactSet SmoothCompactNeighbourhoods IntegralCurrentClassesUP
  MeasureUP MeasureBasic MeasureSplit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentFundamentalCut.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 m Full hFull m).
Local Notation spt := (@current_support R h2 m Full hFull m).
Local Notation E := (@euclidean_fundamental_current R h2 m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable r : R.
Local Notation A := (@metric_closed_ball R XT (0 : XT) r).
Local Notation W := (@metric_open_ball R XT (0 : XT) r).

(** Source for [current_tangent_fundamental_ball_compact]: the
    fixed compact source cut in Federer 4.3.16, p. 457. *)
Lemma current_tangent_fundamental_ball_compact : compact A.
Proof.
have e : A = [set x : XT | NX (x - 0) <= r].
  apply/seteqP; split=> x;
    by rewrite /metric_closed_ball /= real_norm_metric_distanceE
      (real_seminorm_subtract hNX.1).
rewrite e.
exact: (@finite_norm_closed_ball_compact R X m (@coordinate_basis R m)
  (@coordinate_basisP R m) NX hNX 0 r).
Qed.
Local Notation hA := (@compact_euclidean_region_measurable R m A
  current_tangent_fundamental_ball_compact).

(** Source for [current_tangent_fundamental_ball_cut]: the actual
    characteristic restriction E^m ⌞ B(0,r) in the affine filling
    argument of Federer 4.3.16, p. 457. *)
Definition current_tangent_fundamental_ball_cut : C :=
  @euclidean_characteristic_current R h2 m A hA.

(** Source for [current_tangent_fundamental_ball_rectifiable]:
    the compact characteristic cut of 4.3.16, p. 457, is an
    ordinary rectifiable m-current by 4.1.28, p. 386. *)
Lemma current_tangent_fundamental_ball_rectifiable :
  @is_rectifiable_current R h2 m Full hFull m
    current_tangent_fundamental_ball_cut.
Proof.
pose J := @Build_smooth_compact_set R X NX hNX Full A
  (fun _ _ => Logic.I) current_tangent_fundamental_ball_compact.
have [K hJK] := @smooth_compact_neighbourhood_exists R X NX hNX m
  (@coordinate_basis R m) (@coordinate_basisP R m) Full hFull J.
have hRect := @bounded_characteristic_rectifiable_neighbourhood R h2 m
  Full hFull J K hJK A hA (@subset_refl X A).
rewrite /open_euclidean_characteristic_current current_open_restriction_identity
  in hRect.
by exists K.
Qed.

(** Source for [current_tangent_fundamental_ball_support]: the
    support bound on the actual compact cut in 4.3.16, p. 457. *)
Lemma current_tangent_fundamental_ball_support :
  spt current_tangent_fundamental_ball_cut `<=` A.
Proof.
rewrite /current_tangent_fundamental_ball_cut
  euclidean_characteristic_current_restriction.
exact: compact_euclidean_restricted_support
  current_tangent_fundamental_ball_compact.
Qed.

(** Source for [current_tangent_fundamental_ball_germ]: the
    original fundamental cut agrees on the interior ball, as
    required to use compact affine homotopies in 4.3.16, p. 457. *)
Lemma current_tangent_fundamental_ball_germ :
  spt (E - current_tangent_fundamental_ball_cut) `<=` ~` W.
Proof.
have hSub : Full `&` ~` W `<=` ~` W by move=> x [_ hx].
apply: subset_trans _ hSub.
apply: (@current_support_difference_agreement R h2 m m Full hFull E
  current_tangent_fundamental_ball_cut W); first exact: metric_open_ball_open.
move=> phi hSupp.
have hFullMeas := measure_measurable_whole
  (euclidean_lebesgue_is_measure R m).
rewrite -(@euclidean_characteristic_current_whole R h2 m hFullMeas).
apply: (@euclidean_characteristic_current_local_null_agreement R h2 m
  Full A W set0 hFullMeas hA
  (measure_empty (euclidean_lebesgue_is_measure R m))
  _ phi hSupp)=> x hx _.
split; last by [].
move=> _; exact: ltW hx.
Qed.
End CurrentTangentFundamentalCut.

(** Source for [current_tangent_fundamental_ball_boundary]: the
    filling argument of 4.3.16, p. 457 uses only boundary points
    on the actual source sphere, by 4.1.26 and 2.10.30. *)
Lemma current_tangent_fundamental_ball_boundary (R : realType)
    (h2 : (1 + 1 : R) != 0) j (r : R) :
  let X := R_n R j.+1 in
  let NX := inner_norm (@euclidean_inner_productP R j.+1) in
  let hNX := inner_norm_real_norm (@euclidean_inner_productP R j.+1) in
  let XT := real_norm_metric_space hNX in
  let hFull := fun (x : X) (_ : True) =>
    @norm_full_domain_interior R X NX x in
  let Q := @current_tangent_fundamental_ball_cut R h2 j.+1 r in
  @current_support R h2 j.+1 (@setT X) hFull j
    (@current_boundary R h2 j.+1 j (@setT X) hFull Q) `<=`
  [set x : XT | NX x = r].
Proof.
move=> X NX hNX XT hFull Q x hx.
pose A := @metric_closed_ball R XT 0 r.
have [hxA hxOff] := @euclidean_characteristic_boundary_support R h2 j A _
  x hx.
have hB := @metric_closed_ball_boundary_distance R XT 0 r.
have hxB : (closure A `\` interior A) x.
  split; first exact hxA.
  have eInt : @interior XT A = ~` @closure XT (~` A).
    by rewrite -interiorC setCK.
  by rewrite eInt=> hNot; exact: hNot hxOff.
have e : mdist (0 : XT) x = r := hB x hxB.
by move: e; rewrite real_norm_metric_distanceE sub0r inner_normN.
Qed.
