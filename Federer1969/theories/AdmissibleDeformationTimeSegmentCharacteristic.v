(** Federer (1969), 4.1.8, pp. 361-362, with 2.6.2(2), p. 115, and
    2.6.5, p. 120: the oriented time segment [0,1] inside the open
    time domain of a current homotopy is the characteristic current
    E^1 restricted to the closed band J = {t : 0 <= t <= 1}.  The
    Cartesian set of J with a Lebesgue measurable subset of R^p is
    Lebesgue measurable, so the product of the segment with a
    characteristic current is the characteristic current of the
    Cartesian set.  The closed time cylinder index of 4.1.14 has
    exactly the Cartesian carrier J times K.  These facts support the
    rectifiability of [0,1] times Q in 4.1.24, p. 381, used by
    Federer 4.2.2, p. 398. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanOneCoordinate EuclideanBlockCoordinates
  EuclideanBlockMeasure EuclideanCartesianMap EuclideanLebesgueDimensions
  RealMetricBackground ScalarEuclideanApproximateLimits LebesgueScalarMeasure
  MeasureUP MeasureAlmostBasic MeasureFiniteClosure
  PushforwardMeasurabilityTransfer ProductRectangleValue SmoothCompactSet
  CurrentSpaces CurrentCartesianDomain CurrentCartesianProductSealed
  CurrentHomotopyUP CurrentHomotopyDomain CurrentHomotopyTimeSegment
  ScalarSegmentCoordinateValues ScalarOrientedSegmentInterval
  OrientedSegmentOpenRestriction OpenEuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicLocalEquality
  CurrentCartesianEuclideanCharacteristic CurrentCompactTimeCylinder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [euclidean_cartesian_set_lebesgue_measurable]: the
    Cartesian set of two Lebesgue measurable sets is Lebesgue
    measurable, by 2.6.2(2), p. 115, and the identification
    L^(m+n) = L^m x L^n of 2.6.5, p. 120; used for the products
    of characteristic currents in Federer 4.1.8, p. 362. *)
Theorem euclidean_cartesian_set_lebesgue_measurable (R:realType) m n
    (W:set (R_n R m)) (Z:set (R_n R n)):
  measure_measurable (@euclidean_lebesgue_measure R m) W->
  measure_measurable (@euclidean_lebesgue_measure R n) Z->
  measure_measurable (@euclidean_lebesgue_measure R (m+n))
    (@euclidean_cartesian_set R m n W Z).
Proof.
move=>hW hZ.
apply:(measure_pushforward_preimage_measurable
  (can_inj (@euclidean_block_splitK R m n))).
rewrite euclidean_block_measure.
exact:(product_measure_measurable_rectangle (euclidean_lebesgue_is_measure R m)
  (euclidean_lebesgue_is_measure R n) hW hZ).1.
Qed.

(** Source for [current_homotopy_unit_band]: the closed time
    interval {t : 0 <= t <= 1} of the current homotopy in Federer
    4.1.9, p. 363, as a subset of R^1. *)
Definition current_homotopy_unit_band (R:realType):set (R_n R 1%N):=
  [set x|0<=@euclidean_one_project R x<=1].

Section AdmissibleDeformationTimeSegmentCharacteristic.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Local Notation Leb := (@euclidean_lebesgue_measure R 1%N).
Local Notation project := (@euclidean_one_project R).
Local Notation J := (@current_homotopy_unit_band R).
Local Notation I := (project @^-1` (`]0,1[:set (real_line_metric R))).
Local Notation E := (project @^-1`
  ([set 0] `|` [set 1]:set (real_line_metric R))).

(** Source for [current_homotopy_unit_band_ends_null]: the two
    endpoints of [0,1] form an L^1 null set, by the singleton
    nullity of 2.6.5, p. 120, and subadditivity, 2.1.2, p. 53;
    used for E^1 restricted to [0,1] in Federer 4.1.8, p. 362. *)
Lemma current_homotopy_unit_band_ends_null:Leb E=0.
Proof.
rewrite -euclidean_one_project_measure_preimage.
apply:(measure_null_union (lebesgue_scalar_is_measure R));
  exact:lebesgue_scalar_singleton.
Qed.

(** Source for [current_homotopy_unit_band_split]: the closed band
    is the open interval together with its two endpoints, Federer
    4.1.8, p. 362. *)
Lemma current_homotopy_unit_band_split:J=I `|` E.
Proof.
apply/seteqP;split=>x;rewrite /current_homotopy_unit_band /= in_itv /=.
- move=>/andP[h0 h1].
  case:(ltgtP 0 (project x))=>[hp0|hp0|<-];last by right;left.
  + case:(ltgtP (project x) 1)=>[hp1|hp1|->];last by right;right.
    * by left.
    * by have:=lt_le_trans hp1 h1;rewrite ltxx.
  + by have:=le_lt_trans h0 hp0;rewrite ltxx.
- case=>[/andP[h0 h1]|[->|->]];last by rewrite ler01 lexx.
  + by apply/andP;split;apply:ltW.
  + by rewrite lexx ler01.
Qed.

(** Source for [current_homotopy_unit_band_measurable]: the closed
    band [0,1] is L^1 measurable, Federer 4.1.8, p. 362, by
    2.1.3(6), p. 55. *)
Theorem current_homotopy_unit_band_measurable:measure_measurable Leb J.
Proof.
rewrite current_homotopy_unit_band_split.
apply:(measure_measurable_union (euclidean_lebesgue_is_measure R 1%N)).
- exact:scalar_segment_interval_measurable.
- apply:(measure_null_measurable (euclidean_lebesgue_is_measure R 1%N)).
  exact:current_homotopy_unit_band_ends_null.
Qed.

(** Source for [current_homotopy_unit_band_cartesian_measurable]: the
    Cartesian set [0,1] x A0 of a Lebesgue measurable A0 is Lebesgue
    measurable, 2.6.2(2), p. 115, and 2.6.5, p. 120, supporting
    Federer 4.1.8, p. 362. *)
Theorem current_homotopy_unit_band_cartesian_measurable p
    (A0:set (R_n R p)):
  measure_measurable (@euclidean_lebesgue_measure R p) A0->
  measure_measurable (@euclidean_lebesgue_measure R (1+p))
    (@euclidean_cartesian_set R 1%N p J A0).
Proof.
move=>hA0;apply:euclidean_cartesian_set_lebesgue_measurable=>//.
exact:current_homotopy_unit_band_measurable.
Qed.

Variable A:set R.
Hypothesis hA:@is_homotopy_parameter_interval R A.
Local Notation AT := (@current_homotopy_time_domain R A).
Local Notation hAT := (@current_homotopy_time_domain_open R A hA).
Local Notation S0 := (@current_homotopy_time_segment R A hA h2).
Local Notation hJ := current_homotopy_unit_band_measurable.
Local Notation hFull := (fun (x:R_n R 1%N) (_:True)=>
  @norm_full_domain_interior R (R_n R 1%N)
    (inner_norm (@euclidean_inner_productP R 1%N)) x).

(** Source for [current_homotopy_time_segment_characteristic]: the
    oriented segment [0,1] in the open time domain is E^1 restricted
    to {t : 0 <= t <= 1}, the final one-factor assertion of Federer
    4.1.8, p. 362.  The open interval of the full-line identity
    differs from the closed band by an L^1 null set. *)
Theorem current_homotopy_time_segment_characteristic:
  S0=@open_euclidean_characteristic_current R h2 1%N AT hAT J hJ.
Proof.
pose hI:=@scalar_segment_interval_measurable R 0 1.
transitivity (@open_euclidean_characteristic_current R h2 1%N AT hAT I hI).
  have hS:=@scalar_oriented_segment_interval_current R h2 0 1 ltr01.
  rewrite /current_homotopy_time_segment /open_euclidean_characteristic_current.
  rewrite -(oriented_segment_open_restriction h2 hFull hAT (fun _ _=>Logic.I)
    (@scalar_segment_full_domain R 0 1)
    (current_homotopy_time_segment_domain hA)).
  by rewrite hS.
apply:(@open_euclidean_characteristic_local_null_equal R h2 1%N AT hAT I J E
  hI hJ current_homotopy_unit_band_ends_null)=>x _ hE.
rewrite current_homotopy_unit_band_split;split=>[hx|[hx|hx]];
  [by left|exact:hx|by case:hE].
Qed.

(** Source for [current_homotopy_time_segment_characteristic_product]:
    [0,1] x (E^p restricted to A0) is E^(1+p) restricted to
    [0,1] x A0 on the open product domain, Federer 4.1.8, p. 362,
    by the Cartesian characteristic identity there.  A0 is only
    Lebesgue measurable; it need not lie in Z. *)
Theorem current_homotopy_time_segment_characteristic_product p
    (Z:set (R_n R p))
    (hZ:forall x,Z x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R p)) Z x)
    (A0:set (R_n R p))
    (hA0:measure_measurable (@euclidean_lebesgue_measure R p) A0):
  @CartesianCurrentProduct.value R h2 1%N p 1%N p AT Z hAT hZ S0
    (@open_euclidean_characteristic_current R h2 p Z hZ A0 hA0)=
  @open_euclidean_characteristic_current R h2 (1+p) _
    (@current_cartesian_domain_open R 1%N p AT Z hAT hZ)
    (@euclidean_cartesian_set R 1%N p J A0)
    (current_homotopy_unit_band_cartesian_measurable hA0).
Proof.
rewrite current_homotopy_time_segment_characteristic.
exact:current_cartesian_euclidean_characteristic.
Qed.

(** Source for [current_homotopy_unit_band_cylinder_carrier]: the
    closed time cylinder index of Federer 4.1.14, pp. 371-372, built
    from a compact K0 in Z, is exactly the Cartesian set [0,1] x K0;
    hence [0,1] x K0 is a compact subset of the product domain. *)
Theorem current_homotopy_unit_band_cylinder_carrier p
    (Z:set (R_n R p))
    (K0:smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R p)) Z):
  smooth_compact_carrier (@current_compact_time_cylinder R p A Z hA K0)=
    @euclidean_cartesian_set R 1%N p J (smooth_compact_carrier K0).
Proof. by []. Qed.
End AdmissibleDeformationTimeSegmentCharacteristic.
