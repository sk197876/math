(** Federer (1969), 4.3.14, p. 454. The finite interval products
    agree with the radial ray construction on the corresponding balls. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity InnerNorm
  HilbertFormCompactness EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanCartesianMap
  CurrentSpaces CurrentPointEvaluation CurrentSupportGeometry CurrentWholeSupportClosed
  CurrentDirac CurrentCompactElementaryPushforwards CurrentDilation
  CurrentJoinSealed CurrentJoinDomain CurrentJoinSourceCompact CurrentJoinPointAmbientCone CurrentConeHomotopySealed
  OrientedSegmentCurrentSealed ScalarSegmentCoordinateValues
  CurrentAmbientCartesianProduct CurrentAmbientCartesianSupport CurrentProperSupport
  CurrentPushforwardSealed CurrentPushforwardLinear CurrentPushforwardSupport
  CurrentPushforwardDataIndependence CurrentPushforwardCongruence CurrentCompactPushforwardAlgebra CurrentCompactMapProper
  CurrentConeRadialProduct CurrentConeRadialTimeCap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialCaps.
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
Local Notation S := [set x : X n | N n x = 1].
Local Notation p x := (@euclidean_one_project R x).
Local Notation NatTime := [set y : X 1 | 0 <= p y].
Local Notation prod := (@current_ambient_cartesian_product R h2 1 n 1 k).
Local Notation Psh T hT := (@CurrentPushforward.value R h2 m n d (U m) (U n)
  (hU m) (hU n) T H im hH hT).
Local Notation ray := (@current_cone_positive_ray R h2).
Local Notation seg := (@current_cone_time_cap R h2).
Local Notation hseg r hr := (@current_cone_time_cap_nonnegative R h2 r hr).
Local Notation Point := (@dirac_current R h2 n (U n) (hU n) 0).
Local Notation hPoint := (@current_compact_dirac_support R h2 n (U n) (hU n) 0 Logic.I).

(** Federer (1969), 4.1.11, p. 364, the unit interval used in
    the join is the time cap of radius one from 4.3.14, p. 454. *)
Lemma current_cone_time_cap_one_segment : @current_join_time_segment R h2 = seg 1.
Proof.
rewrite /current_join_time_segment /current_cone_time_cap.
exact: f_equal (Prop_irrelevance _ _).
Qed.

Variable Q : C n k.
Hypothesis hQ : spt n k Q `<=` S.

(** Federer (1969), 4.3.14, p. 454, [h#([0,r] × Q)].
    Its support properness is the one used for the infinite ray,
    since the interval is contained in the nonnegative half-line. *)
Definition current_cone_radial_cap (r : R) (hr : 0<r) : C n d :=
  Psh (prod (seg r) Q) (@current_cone_radial_cartesian_proper R h2 n k (seg r) Q (hseg r hr) hQ).

Local Lemma current_cone_cap_support_nonnegative r (hr : 0<r) :
  spt 1 1 (ray - seg r) `<=` NatTime.
Proof.
move=> y hy; exact: le_trans (ltW hr) (@current_cone_time_tail_support R h2 r hr y hy).
Qed.

(** Federer (1969), 4.3.14, p. 454. The tail current is supported
    where [t>=r] and [|x|=1]. The support bound of 4.1.7, p. 359,
    and the product support of 4.1.8, p. 360, put its image in
    the complement of the open ball. *)
Lemma current_cone_radial_cap_tail_support r (hr : 0<r) :
  spt n d (@current_cone_radial_product R h2 n k Q hQ - current_cone_radial_cap hr)
    `<=` [set x : X n | r <= N n x].
Proof.
pose A := prod (seg r) Q.
pose B := prod ray Q.
pose T := prod (ray - seg r) Q.
pose hA := @current_cone_radial_cartesian_proper R h2 n k (seg r) Q (hseg r hr) hQ.
pose hB := @current_cone_radial_product_proper R h2 n k Q hQ.
pose hT := @current_cone_radial_cartesian_proper R h2 n k (ray - seg r) Q
  (current_cone_cap_support_nonnegative hr) hQ.
have eT : (-1:R) *: A + B = T.
  by rewrite /A /B /T -((@current_ambient_cartesian_product_bilinear R h2 1 n 1 k).1 Q)
    scaleN1r addrC.
pose hD := match esym eT in _ = T' return
    @is_current_proper_on_support R h2 m n d (U m) (hU m) (U n) T' H im with
  | erefl => hT
  end.
have hL := @current_pushforward_linear R h2 m n d (U m) (U n) (hU m) (hU n)
  H im hH (-1) A B hA hB hD.
have hC := @current_pushforward_current_congruence R h2 m n d
  (U m) (U n) (hU m) (hU n) H im hH _ T hD hT eT.
have eD : @current_cone_radial_product R h2 n k Q hQ - current_cone_radial_cap hr = Psh T hT.
  have h := etrans (esym hL) hC.
  by rewrite scaleN1r addrC in h.
rewrite eD=> x hx.
have [z hz eZ] := @current_pushforward_support_image R h2 m n d
  (U m) (U n) (hU m) (hU n) T H im hH hT x hx.
rewrite /T current_ambient_cartesian_support in hz.
pose v := @euclidean_block_split R 1 n z.
have [ht hw] : spt 1 1 (ray-seg r) v.1 /\ spt n k Q v.2 := hz.
have hrT := @current_cone_time_tail_support R h2 r hr v.1 ht.
have hw1 := @hQ _ hw.
have ht0 := le_trans (ltW hr) hrT.
change (r <= N n x).
rewrite -eZ current_cone_radial_map_values inner_normZ.
by change (r <= `|p v.1| * N n v.2); rewrite (ger0_norm ht0) hw1 mulr1.
Qed.

(** Federer (1969), 4.3.14, p. 454, identifies the unit interval
    product image with the actual join of 4.1.11, p. 365. *)
Lemma current_cone_radial_unit_cap_join
    (hQc : @compact (XT n) (spt n k Q)) :
  current_cone_radial_cap (@ltr01 R) =
    @CurrentJoin.value R h2 n 0%N k Point Q hPoint hQc.
Proof.
have h := @current_join_point_ambient_cone R h2 n k 0 Q hQc.
rewrite /current_cone_radial_cap h.
pose hA := @current_cone_radial_cartesian_proper R h2 n k (seg 1) Q
  (hseg 1 (@ltr01 R)) hQ.
pose hB := @current_ambient_cartesian_product_compact R h2 1 n 1 k
  (@current_join_time_segment R h2) Q (@current_join_time_segment_compact R h2) hQc.
have eProd : prod (seg 1) Q = prod (@current_join_time_segment R h2) Q
  by rewrite current_cone_time_cap_one_segment.
pose B := prod (@current_join_time_segment R h2) Q.
pose hProperB := @current_compact_map_proper R h2 m n d (U m) (U n) (hU m) B H im
  (norm_class_continuous (hH 0%N)) hB.
have hFirst := @current_pushforward_current_congruence R h2 m n d
  (U m) (U n) (hU m) (hU n) H im hH (prod (seg 1) Q) B hA hProperB eProd.
have hSecond : Psh B hProperB =
    @current_compact_map_pushforward R h2 m n (U m) (U n) (hU m) (hU n)
    H im (@current_cone_homotopy_full_smooth R n 0) d B hB.
  exact: current_pushforward_data_independent.
exact: (etrans hFirst hSecond).
Qed.
End CurrentConeRadialCaps.
