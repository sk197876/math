(** Federer (1969), 4.3.14, p. 454. Removing the finite segment
    from the positive time ray leaves a current supported at times
    greater than or equal to the segment endpoint. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  FiniteCoordinates FiniteExteriorPowers AlternatingPairing PairingLinear
  EuclideanOneCoordinate EuclideanLebesgueDimensions RealMetricBackground
  CurrentSpaces CurrentDomain CurrentSupportGeometry CurrentSupportAgreement
  HalflineCurrentSupport CurrentMeasurableRestriction EuclideanFundamentalCurrent
  EuclideanFundamentalCurrentVariation EuclideanCharacteristicRestriction FlatBoxRigidityBoundaryMass
  OrientedSegmentCurrentSealed ScalarSegmentCoordinateValues ScalarOrientedSegmentInterval
  OrientedSegmentCurrentSupport CurrentSegmentCompactSet
  MapSliceLocalFlat MeasureUP MeasureSubsetIntegral MeasureIntegralUniqueness
  SummableRealFunctionUP RealSubsetIntegralGraph CurrentConeRadialProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialTimeCap.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation Y := (R_n R 1).
Local Notation N := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation YT := (real_norm_metric_space hN).
Local Notation U := (@setT Y).
Local Notation hU := (fun (x : Y) (_ : True) => norm_full_domain_interior N x).
Local Notation C := (@current_space R h2 1 U hU 1).
Local Notation DT := (@current_test_space R h2 1 U hU 1).
Local Notation spt := (@current_support R h2 1 U hU 1).
Local Notation tspt := (@current_test_support R h2 1 1 U hU).
Local Notation tv := (@current_test_value R h2 1 U hU 1).
Local Notation cv := (@current_value R h2 1 U hU 1).
Local Notation time := (@euclidean_one_project R).
Local Notation E := (@euclidean_one_embed R).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation Top := (e_lambda (@coordinate_basis R 1) (ord_tuple 1)).
Local Notation Ray := (@current_cone_positive_ray R h2).

(** Federer (1969), 4.3.14, p. 454, [0,r] is the original
    oriented segment from 4.1.8, p. 362. *)
Definition current_cone_time_cap (r : R) : C :=
  @OrientedSegmentCurrent.value R h2 1 U hU (E 0) (E r) (@scalar_segment_full_domain R 0 r).

Lemma current_cone_time_cap_compact r : @compact YT (spt (current_cone_time_cap r)).
Proof.
exact: (current_support_compact_bound (@oriented_segment_current_support R h2 1 U hU
  (E 0) (E r) (@scalar_segment_full_domain R 0 r))).
Qed.

(** Federer (1969), 4.1.8, p. 362. The original interval
    restriction leaves the finite time segment supported in the
    nonnegative half-line whenever its endpoint is positive. *)
Lemma current_cone_time_cap_nonnegative r : 0<r ->
  spt (current_cone_time_cap r) `<=` [set y : Y | 0<=time y].
Proof.
move=> hr.
rewrite /current_cone_time_cap (@scalar_oriented_segment_interval_restriction R h2 0 r hr)
  /euclidean_fundamental_restricted_current.
apply: flat_box_restriction_support_closed.
- exact: (@continuous_closedP YT (real_line_metric R) time).1
    (@halfline_support_coordinate_continuous R) _ (@closed_ge R 0).
move=> z hz.
have hI : ((time (set_val z)) \in `]0,r[)%R := hz.
move: hI; rewrite in_itv /= => /andP [h0 _]; exact: ltW h0.
Qed.

(** Federer (1969), 4.3.14, p. 454. The scalar test integrals of
    [P] and [[0,r]] agree on tests supported at times [t<r].
    The original interval restriction is 4.1.8, p. 362. *)
Lemma current_cone_time_tail_support r : 0<r ->
  spt (Ray - current_cone_time_cap r) `<=` [set y : Y | r<=time y].
Proof.
move=> hr.
pose W := [set y : Y | time y < r].
have hW : @open YT W := (@continuousP YT (real_line_metric R) time).1
  (@halfline_support_coordinate_continuous R) _ (@open_lt R r).
have hEq (psi : DT) : tspt psi `<=` W -> cv Ray psi = cv (current_cone_time_cap r) psi.
  move=> hSupp.
  pose F y := pairing Top (tv psi y).
  pose Pos := [set y : Y | 0<time y].
  pose I := time @^-1` (`]0,r[ : set (real_line_metric R)).
  pose G y := if pselect (Pos y) then F y else 0.
  have hOn y : Pos y -> G y = F y by rewrite /G; case: pselect.
  have hOff y : ~ Pos y -> G y = 0 by rewrite /G; case: pselect.
  have hI : is_measure_subset_integral Leb I (real_total_integrand F)
      (cv (current_cone_time_cap r) psi)%:E.
    rewrite /current_cone_time_cap (@scalar_oriented_segment_interval_restriction R h2 0 r hr).
    exact: euclidean_fundamental_restricted_action.
  have hIOn y : I y -> G y=F y.
    move=> hy; apply: hOn.
    have h := hy; change (is_true ((time y \in `]0,r[)%R)) in h.
    by move: h; rewrite in_itv /= => /andP [h _].
  have hIOff y : ~ I y -> G y=0.
    move=> hy; rewrite /G; case: pselect=> // hPos.
    have hyW : ~ W y.
      move=> hw; apply: hy.
      change (is_true ((time y \in `]0,r[)%R)); by rewrite in_itv /= hPos hw.
    have hz := @map_slice_test_value_outside R h2 1 U hU 1 psi y Logic.I
      (fun h => hyW (hSupp y h)).
    by rewrite /F hz -pairing_rightE linear0.
  have ha := (@real_subset_integral_total R Y Leb Pos F G (cv Ray psi)%:E hOn hOff).1
    (@current_cone_positive_ray_action R h2 psi).
  have hb := (@real_subset_integral_total R Y Leb I F G (cv (current_cone_time_cap r) psi)%:E
    hIOn hIOff).1 hI.
  exact: EFin_inj (measure_integral_unique ha hb).
move=> y hy.
have h := @current_support_difference_agreement R h2 1 1 U hU Ray
  (current_cone_time_cap r) W hW hEq y hy.
change (r <= time y).
rewrite leNgt; apply/negP=> hyW.
exact: (h.2 hyW).
Qed.
End CurrentConeRadialTimeCap.
