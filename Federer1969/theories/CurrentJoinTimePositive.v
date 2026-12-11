(** Federer (1969), 4.1.32, p. 393: in the cone
    restriction argument the preservation of the strict side is used
    only at positive time. The excluded time zero is null for the
    actual old segment variation, by its literal Lebesgue image law.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanOneCoordinate CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentJoinDomain
  CurrentJoinTimeRepresentation CurrentSegmentParameter CurrentSegmentMapUP
  CurrentSegmentMapSealed CurrentSegmentMeasureUP CurrentSegmentMeasureSealed
  ScalarSegmentCoordinateValues DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP OpenSubspaceMeasure LebesgueScalarMeasure
  MeasureUP MeasureAlmostUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_join_time_positive_conull]: the actual time
    variation is concentrated on 0<t<=1, the null endpoint
    qualification needed by the second containment in Federer
    4.1.32, p. 393. No assertion is made that the two sides are
    preserved at time zero. *)
Theorem current_join_time_positive_conull (R:realType) (h2:(1+1:R)!=0):
  measure_almost_everywhere
    (@NormalisedCurrent.measure R h2 1%N 1%N (fun _=>True)
      (fun (x:R_n R 1%N) (_:True)=>
        @norm_full_domain_interior R (R_n R 1%N)
          (inner_norm (@euclidean_inner_productP R 1%N)) x)
      (@current_join_time_segment R h2) (@current_join_time_representable R h2))
    [set t|0<@euclidean_one_project R (set_val t)<=1].
Proof.
pose Time:set (R_n R 1%N):=fun _=>True.
pose TT:=current_domain R 1%N Time.
pose Segment:=@current_join_time_segment_domain R.
pose Path:=@SegmentCurrentPath.value R 1%N Time
  (@euclidean_one_embed R 0) (@euclidean_one_embed R 1) Segment.
have hValue (t:current_segment_parameter R):
    @euclidean_one_project R (set_val (Path t))=set_val t.
  rewrite (@SegmentCurrentPath.laws R 1%N Time
    (@euclidean_one_embed R 0) (@euclidean_one_embed R 1) Segment t)
    scalar_segment_parameter_value euclidean_one_embedK subr0 mul1r ?add0r ?addr0.
  by [].
rewrite /measure_almost_everywhere (@current_join_time_variation R h2
  (@current_join_time_representable R h2)) /current_join_time_measure
  ((@SegmentCurrentMeasure.laws R 1%N Time
    (@euclidean_one_embed R 0) (@euclidean_one_embed R 1) Segment).2
    (~` [set t:TT|0<@euclidean_one_project R (set_val t)<=1]))
  /current_segment_parameter_measure /open_subspace_measure.
have hBad:(set_val @`
    (Path @^-1` (~` [set t:TT|0<@euclidean_one_project R (set_val t)<=1])))=
    ([set 0]:set R).
  apply/seteqP;split.
  - move=>x [t ht <-].
    have hBand:=set_valP t.
    move:hBand;rewrite /mkset in_itv /=;move/andP=>[ht0 ht1].
    have htZero:set_val t=0.
      apply/eqP;rewrite eq_le ht0 andbT.
      rewrite leNgt;apply/negP=>htPositive.
      apply:ht.
      change (is_true (0 < @euclidean_one_project R (set_val (Path t)) <= 1)).
      rewrite hValue; exact/andP.
    exact:htZero.
  - move=>x hx;change (x=0) in hx;subst x.
    have hZero:(`[0,1]:set R) 0 by rewrite /mkset in_itv /= lexx ler01.
    pose t:current_segment_parameter R:=exist _ (0:R) (mem_set hZero).
    exists t;last by [].
    move=>hPositive.
    change (is_true (0 < @euclidean_one_project R (set_val (Path t)) <= 1)) in hPositive.
    move:hPositive;rewrite hValue /= ltxx andFb.
    by [].
rewrite hBad;exact:lebesgue_scalar_singleton.
Qed.
