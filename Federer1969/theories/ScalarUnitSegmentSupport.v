(** Federer (1969), 4.1.8, p.362,
    supporting the exact support in 4.1.31,
    p.390: the actual positive scalar
    unit segment has the whole closed
    unit interval as its current support.
    Use its original unit Radon representation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerNormTopologyAdapters HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanOneCoordinate EuclideanOpenPositiveMass
  ScalarEuclideanApproximateLimits RealMetricBackground RealOpenIntervals
  RealIntervalClosureEndpoints ScalarCurrentIntervalCompact CurrentDomain CurrentSpaces
  ExteriorGrading ExteriorPowers CurrentCoefficientNorms EuclideanTopCurrentMass CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentUnitRepresentationVariation CurrentRadonAnnihilation
  CurrentWholeSupportClosed CurrentJoinDomain CurrentSegmentParameter
  CurrentSegmentMapUP CurrentSegmentMapSealed CurrentSegmentMeasureSealed
  OrientedSegmentCurrentRepresentation ScalarSegmentCoordinateValues
  MeasureUP MeasureBasic OpenSubspaceMeasure LebesgueScalarMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [scalar_open_set_positive_measure]:
    nonempty scalar open sets have positive
    original Lebesgue measure, through the existing
    R=R1 measure-preserving coordinate identification.
    See Federer 4.1.8, p. 362. *)
Lemma scalar_open_set_positive_measure (R : realType)
    (W : set (real_line_metric R)) (t : real_line_metric R) :
  open W -> W t -> (0<@lebesgue_scalar_measure R W)%E.
Proof.
move=> hW ht.
rewrite euclidean_one_project_measure_preimage.
apply: (@euclidean_open_positive_mass R 1%N
  ((@euclidean_one_project R) @^-1` W) (@euclidean_one_embed R t)).
- pose XT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 1%N)).
  apply: (@inner_norm_openP R (R_n R 1%N) (@euclidean_inner_product R 1%N)
    (@euclidean_inner_productP R 1%N) ((@euclidean_one_project R) @^-1` W)).2.
  exact ((@continuousP XT (real_line_metric R) (@euclidean_one_project R)).1
    (@scalar_current_project_continuous R) W hW).
- by rewrite /= euclidean_one_embedK.
Qed.

Section ScalarUnitSegmentSupport.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X := (R_n R 1%N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 1%N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R 1%N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation S := (@current_join_time_segment R h2).
Local Notation support := (@current_support R h2 1%N Full hFull 1%N).
Local Notation AT := (current_domain R 1%N Full).
Local Notation F := (@SegmentCurrentPath.value R 1%N Full
  (@euclidean_one_embed R 0) (@euclidean_one_embed R 1)
  (@current_join_time_segment_domain R)).
Local Notation gamma := (@SegmentCurrentMeasure.value R 1%N Full
  (@euclidean_one_embed R 0) (@euclidean_one_embed R 1)
  (@current_join_time_segment_domain R)).
Local Notation velocity := (exterior_first_inclusion X
  (@euclidean_one_embed R 1-@euclidean_one_embed R 0)).

(** Source for [scalar_unit_segment_interior_support]:
    every interior point has positive segment
    variation in each open neighbourhood, so
    no original annihilation region contains it.
    See Federer 4.1.8, p. 362. *)
Theorem scalar_unit_segment_interior_support (t : R) :
  0<t -> t<1 -> support S (@euclidean_one_embed R t).
Proof.
move=> ht0 ht1; split; first exact: Logic.I.
move=> [W [[hW hZero] hWt]].
have hRep := @oriented_segment_current_representation R h2 1%N Full hFull
  (@euclidean_one_embed R 0) (@euclidean_one_embed R 1)
  (@current_join_time_segment_domain R).
have hT : @is_integration_representable_current R h2 1%N 1%N Full hFull S.
  exists gamma, (fun _ : AT => velocity); exact: hRep.
have hUnit : forall x : AT,@current_vector_mass R h2 1%N 1%N velocity= 1.
  move=> x; by rewrite scalar_segment_velocity subr0 scale1r
    euclidean_top_current_vector_mass_one.
have hMeasure := @current_unit_representation_variation R h2 1%N 1%N Full hFull
  S gamma (fun _ : AT => velocity) hRep hUnit hT.
have hNull := @current_radon_annihilation_null R h2 1%N 1%N Full hFull S hT W
  (conj hW hZero).
rewrite hMeasure (@SegmentCurrentMeasure.laws R 1%N Full
  (@euclidean_one_embed R 0) (@euclidean_one_embed R 1)
  (@current_join_time_segment_domain R)).2
  /current_segment_parameter_measure /open_subspace_measure in hNull.
pose V : set (real_line_metric R) :=
  ((@euclidean_one_embed R) @^-1` W) `&` real_open_interval 0 1.
have hV : open V.
  apply: openI; last exact: real_open_interval_open.
  exact: ((@continuousP (real_line_metric R) XT (@euclidean_one_embed R)).1
    (@scalar_current_embed_continuous R) W hW).
have htV : V t by split; last by split.
have hPositive := @scalar_open_set_positive_measure R V t hV htV.
have hSubset : V `<=` set_val @` (F @^-1` (set_val @^-1` W)).
  move=> s [hs [hs0 hs1]].
  have hsI : (`[0,1] : set (real_line_metric R)) s.
    by rewrite /mkset in_itv /= (ltW hs0) (ltW hs1).
  pose q : current_segment_parameter R := exist _ s (mem_set hsI).
  exists q; last reflexivity.
  change (W (set_val (F q))).
  rewrite (@SegmentCurrentPath.laws R 1%N Full
    (@euclidean_one_embed R 0) (@euclidean_one_embed R 1)
    (@current_join_time_segment_domain R) q) scalar_segment_parameter_value.
  by rewrite /= subr0 mul1r addr0.
have hMono := @measure_mono R (real_line_metric R) (@lebesgue_scalar_measure R)
  (@lebesgue_scalar_is_measure R) V _ hSubset.
rewrite hNull in hMono.
by have := lt_le_trans hPositive hMono; rewrite ltxx.
Qed.

(** Source for [scalar_unit_segment_support]: the
    scalar segment support is exactly the
    literal closed interval; ambient closedness
    adds both original endpoints to the
    interior support just proved.
    See Federer 4.1.8, p. 362. *)
Theorem scalar_unit_segment_support :
  support S=[set x | 0<=@euclidean_one_project R x<=1].
Proof.
have hClosed : closed ((@euclidean_one_embed R) @^-1` support S : set (real_line_metric R)).
  exact: ((@continuous_closedP (real_line_metric R) XT (@euclidean_one_embed R)).1
    (@scalar_current_embed_continuous R)
    (support S) (@current_whole_support_closed R h2 1%N 1%N hFull S)).
have hInside : real_open_interval (0:R) 1 `<=`
    ((@euclidean_one_embed R) @^-1` support S).
  move=> t [ht0 ht1]; exact: scalar_unit_segment_interior_support ht0 ht1.
have hAt0 : support S (@euclidean_one_embed R 0).
  exact (@hClosed 0 (@closureS (real_line_metric R) _ _ hInside 0
    (@real_open_interval_left_endpoint_closure R 0 1 ltr01))).
have hAt1 : support S (@euclidean_one_embed R 1).
  exact (@hClosed 1 (@closureS (real_line_metric R) _ _ hInside 1
    (@real_open_interval_right_endpoint_closure R 0 1 ltr01))).
apply: funext=> x; apply: propext; split.
- have hEvidence : @scalar_segment_full_domain R 0 1=
      @current_join_time_segment_domain R := Prop_irrelevance _ _.
  have hBound := @scalar_current_segment_interval_support R h2 0 1 0 1
    (lexx 0) ler01 (lexx 1) x.
  by rewrite hEvidence in hBound.
- move=> hx; have [hx0 hx1] := andP hx.
  rewrite -(@euclidean_one_projectK R x).
  case: (eqVneq (@euclidean_one_project R x) 0)=> [->|h0]; first exact: hAt0.
  case: (eqVneq (@euclidean_one_project R x) 1)=> [->|h1]; first exact: hAt1.
  apply: scalar_unit_segment_interior_support.
  - by rewrite lt_neqAle eq_sym h0 hx0.
  - by rewrite lt_neqAle h1 hx1.
Qed.
End ScalarUnitSegmentSupport.
