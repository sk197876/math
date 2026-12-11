(** Federer (1969), 4.1.32, p. 393: the point-join
    restriction identity at a centre on the cutting hyperplane.
    The proof follows the original cone homotopy: apply the old
    Borel pushforward restriction law to [0,1] times T, remove only
    the null time-zero exception, and use the exact spatial
    Cartesian restriction.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanBlockLinearMaps
  EuclideanCartesianMap CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  CurrentDirac CurrentCompactElementaryPushforwards CurrentSupportGeometry
  CurrentCartesianDomain CurrentCartesianProductSealed CurrentCartesianCompactCurrents
  CurrentJoinDomain CurrentJoinSourceCompact CurrentJoinSealed CurrentJoinPointCone
  CurrentJoinTimeProductRepresentation CurrentConeHomotopySealed
  CurrentConeHomotopyClass CurrentCompactMapProper CurrentCompactPushforwardAlgebra
  CurrentProperSupport CurrentProperSupportDomain CurrentPushforwardSealed
  CurrentPushforwardVariation CurrentPushforwardCongruence
  CurrentBorelRestrictionWitnesses CurrentRestrictionAlmostSets
  CurrentMeasurableRestriction NormalisedCurrentSealed
  HalfspaceCurrentRestriction HalfspaceCurrentRestrictionAlgebra
  HalfspaceCurrentRestrictionCompact HalfspaceDomainBorel
  CurrentTimeProductHalfspaceRestriction CurrentTimeConeHalfspaceAlmost
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  TopologicalBorel BorelFunctionBasic BorelRegularMeasureUP RadonMeasureUP
  RadonBorelRegularity MeasureUP MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PointJoinHalfspaceRestriction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation Time:=(fun _:R_n R 1%N=>True).
Local Notation hTime:=(fun (t:R_n R 1%N) (_:True)=>
  @norm_full_domain_interior R (R_n R 1%N)
    (inner_norm (@euclidean_inner_productP R 1%N)) t).
Local Notation TimeX:=(@euclidean_cartesian_set R 1%N n Time Full).
Local Notation hTimeX:=(@current_cartesian_domain_open R 1%N n
  Time Full hTime hFull).
Local Notation CT:=(current_domain R (1+n)%N TimeX).
Local Notation XT:=(current_domain R n Full).
Variable a:Hom X R^o.
Variable c:R.
Variable v:X.
Hypothesis hv:a v=c.
Variable T:@current_space R h2 n Full hFull j.
Hypothesis hT:@is_integration_representable_current R h2 n j Full hFull T.
Hypothesis hCompact:@compact (real_norm_metric_space hNX)
  (@current_support R h2 n Full hFull j T).
Local Notation Point:=(@dirac_current R h2 n Full hFull v).
Local Notation hPoint:=(@current_compact_dirac_support R h2 n Full hFull v I).
Local Notation Join:=(@CurrentJoin.value R h2 n 0%N j Point T hPoint hCompact).
Local Notation Segment:=(@current_join_time_segment R h2).
Local Notation hSegment:=(@current_join_time_segment_compact R h2).
Local Notation P:=(@CartesianCurrentProduct.value R h2 1%N n 1%N j
  Time Full hTime hFull Segment T).
Local Notation hP:=(@current_join_time_product_representable R h2 n j
  Full hFull T hT).
Local Notation hCompactP:=(@current_cartesian_compact_currents R h2
  1%N n 1%N j Time Full hTime hFull Segment T hSegment hCompact).
Local Notation H:=(@CurrentConeHomotopy.value R n v).
Local Notation hImage:=(fun (z:R_n R (1+n)%N) (_:TimeX z)=>Logic.I).
Local Notation hClass:=(@current_cone_homotopy_smooth R n v Full hFull).
Local Notation hp:=(@current_compact_map_proper R h2 (1+n)%N n (1+j)%N
  TimeX Full hTimeX P H hImage (norm_class_continuous (hClass 0%N)) hCompactP).
Local Notation ImageP:=(@CurrentPushforward.value R h2 (1+n)%N n (1+j)%N
  TimeX Full hTimeX hFull P H hImage hClass hp).
Local Notation hImageP:=(@current_pushforward_representable R h2
  (1+n)%N n (1+j)%N TimeX Full hTimeX hFull P hP H hImage hClass hp).
Local Notation CutT:=(@halfspace_current_restriction R h2 n j
  Full hFull a c T hT).
Local Notation hCutTCompact:=(@halfspace_current_restriction_compact R h2
  n j Full hFull a c T hT hCompact).
Local Notation CutP:=(@CartesianCurrentProduct.value R h2 1%N n 1%N j
  Time Full hTime hFull Segment CutT).
Local Notation hCutPCompact:=(@current_cartesian_compact_currents R h2
  1%N n 1%N j Time Full hTime hFull Segment CutT hSegment hCutTCompact).

(** Source for [point_join_compact_representable]: the point join
    used in the halfspace proof is represented whenever its compact
    spatial factor is, by the original product and image laws,
    supporting Federer 4.1.32, p. 393. *)
Theorem point_join_compact_representable:
  @is_integration_representable_current R h2 n (1+j)%N Full hFull Join.
Proof.
have hJoin:=@current_join_point_is_cone R h2 n j v T hCompact.
rewrite /current_join_cone_image in hJoin.
have hActual:Join=ImageP:=hJoin.
rewrite hActual;exact:hImageP.
Qed.

(** Source for [point_join_halfspace_restriction]:
    (delta_v join T) restricted A equals delta_v join (T restricted A)
    when a(v)=c, the central identity of Federer 4.1.32, p. 393.
    Every representation witness for the original join is allowed.
    No normality, finite mass or null-boundary premise is added. *)
Theorem point_join_halfspace_restriction
    (hJoin:@is_integration_representable_current R h2 n (1+j)%N
      Full hFull Join):
  @halfspace_current_restriction R h2 n (1+j)%N Full hFull a c Join hJoin=
    @CurrentJoin.value R h2 n 0%N j Point CutT hPoint hCutTCompact.
Proof.
pose B:set XT:=[set y|a (set_val y)<=c].
pose Map:=@current_map_on_domain R (1+n)%N n TimeX Full H hImage.
pose A:set CT:=Map @^-1` B.
pose b:=hom_comp a (@euclidean_last_block_map R 1%N n).
pose Spatial:set CT:=[set z|b (set_val z)<=c].
pose mu:=@NormalisedCurrent.measure R h2 (1+n)%N (1+j)%N
  TimeX hTimeX P hP.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 (1+n)%N (1+j)%N TimeX hTimeX P hP).
pose hm:=distribution_representation_measure hBase.
pose hr:=distribution_representation_radon hBase.
have hB:borel_set B:=@halfspace_domain_borel R n Full a c.
have hMap:continuous Map:=@current_map_on_domain_continuous R
  (1+n)%N n TimeX Full H hImage (norm_class_continuous (hClass 0%N)).
have hAM:measure_measurable mu A:=@borel_regular_borel_measurable R CT mu hm
  (radon_borel_regular hm hr) A
  (borel_function_preimage (continuous_borel_function hMap) hB).
pose hSpatial:=@halfspace_current_restriction_measurable R h2 (1+n)%N
  (1+j)%N TimeX hTimeX b c P hP.
pose Restricted:=@current_measurable_restriction R h2 (1+n)%N
  (1+j)%N TimeX hTimeX P hP A hAM.
have hSides:measure_almost_everywhere mu [set z|A z<->Spatial z].
  have hOld:=@current_time_cone_halfspace_almost R h2 n j a c v hv T hT hP.
  apply:(@measure_almost_everywhere_mono R CT mu hm _ _ _ hOld)=>z hz.
  change ((a (H (set_val z))<=c) <->
    (hom_comp a (@euclidean_last_block_map R 1%N n) (set_val z)<=c)).
  rewrite hom_compE;exact:hz.
have hSourceFirst:=@current_measurable_restriction_almost_sets R h2
  (1+n)%N (1+j)%N TimeX hTimeX P hP A Spatial hAM hSpatial hSides.
have hSourceSecond:=@current_time_product_halfspace_restriction R h2
  n j Full hFull T hT hP a c.
have hSource:Restricted=CutP:=eq_trans hSourceFirst hSourceSecond.
have hCompactRestricted:@compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R (1+n)%N)))
    (@current_support R h2 (1+n)%N TimeX hTimeX (1+j)%N Restricted).
  rewrite hSource;exact:hCutPCompact.
pose hProperRestricted:=@current_compact_map_proper R h2 (1+n)%N n (1+j)%N
  TimeX Full hTimeX Restricted H hImage
  (norm_class_continuous (hClass 0%N)) hCompactRestricted.
pose hProperCutP:=@current_compact_map_proper R h2 (1+n)%N n (1+j)%N
  TimeX Full hTimeX CutP H hImage
  (norm_class_continuous (hClass 0%N)) hCutPCompact.
pose hBM:=@halfspace_current_restriction_measurable R h2 n (1+j)%N
  Full hFull a c ImageP hImageP.
have hBorel:=@current_pushforward_borel_restriction_witnesses R h2
  (1+n)%N n (1+j)%N TimeX Full hTimeX hFull P hP H hImage hClass hp
  B hB hAM hBM hProperRestricted.
have hPushed:=@current_pushforward_current_congruence R h2 (1+n)%N n
  (1+j)%N TimeX Full hTimeX hFull H hImage hClass
  Restricted CutP hProperRestricted hProperCutP hSource.
have hJoinEqual:=@current_join_point_is_cone R h2 n j v T hCompact.
rewrite /current_join_cone_image in hJoinEqual.
have hRestrictionEqual:=@halfspace_restriction_congruence R h2 n (1+j)%N
  Full hFull a c Join ImageP hJoin hImageP hJoinEqual.
have hCutJoin:=@current_join_point_is_cone R h2 n j v CutT hCutTCompact.
rewrite /current_join_cone_image in hCutJoin.
exact:eq_trans hRestrictionEqual
  (eq_trans (esym hBorel) (eq_trans hPushed (esym hCutJoin))).
Qed.
End PointJoinHalfspaceRestriction.
