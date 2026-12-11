(** Federer (1969), 4.5.9 (14), p. 493. Where local representatives
    agree, their original ambient variations agree on every set
    inside the common open patch, by the open trace in 4.1.7. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormBoundedLinearTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentEvaluation CurrentDomain
  CurrentSupportGeometry CurrentOpenRestriction CurrentOpenRestrictionLocality
  CurrentIntegrationCriterion CurrentLocalOpenTraceRepresentation
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentVariationCongruence NormalisedCurrentSealed
  OpenSubtypeTraceMeasure MeasureRestriction MeasurePushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreSectionOpenGermVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N d : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 N U hU d).
Local Notation D := (@current_test_space R h2 N U hU d).
Local Notation cv := (@current_value R h2 N U hU d).
Local Notation spt := (@current_test_support R h2 N d U hU).
Local Notation rep := (@is_integration_representable_current R h2 N d U hU).
Local Notation gamma T hT :=
  (@CurrentOpenAmbientVariation.value R h2 N d U hU T hT).
Local Notation UT := (current_domain R N U).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 N d U hU T hT).

(** Source for [subgraph_core_section_germ_variation]: locality of
    the ambient variation in the proof of Federer 4.5.9 (14), p. 493,
    by the actual open-domain test extension and variation trace. *)
Lemma subgraph_core_section_germ_variation (P Q : C)
    (hP : rep P) (hQ : rep Q) (W : set XT) :
  open W -> W `<=` U ->
  (forall phi : D, spt phi `<=` W -> cv P phi = cv Q phi) ->
  forall A : set XT, A `<=` W -> gamma P hP A = gamma Q hQ A.
Proof.
move=> hW hWU hAgree A hAW.
have hWInt x : W x -> norm_domain_interior NX W x.
  move=> hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).2.
  exact: (@open_nbhs_nbhs XT x W (conj hW hx)).
pose res := @current_open_restriction R h2 N d W U hWInt hU hWU.
have eRes : res P = res Q.
  apply: (@current_values_extensional R h2 N d W hWInt) => phi.
  rewrite !current_open_restriction_evaluation.
  apply: hAgree.
  rewrite (@current_open_test_extension_support R h2 N d W U hWInt hU hWU).
  by move=> x [].
have hResP := @current_local_open_restriction_representable R h2 N d
  W U hWInt hU hWU P hP.
have hResQ := @current_local_open_restriction_representable R h2 N d
  W U hWInt hU hWU Q hQ.
have eMu := @current_variation_current_congruence R h2 N d W hWInt
  (res P) (res Q) hResP hResQ eRes.
rewrite (@current_local_open_restriction_variation R h2 N d
  W U hWInt hU hWU P hP hResP)
  (@current_local_open_restriction_variation R h2 N d
    W U hWInt hU hWU Q hQ hResQ) in eMu.
pose incl := @open_subtype_inclusion XT W U hWU.
have eTrace := congr1 (measure_pushforward incl) eMu.
rewrite !open_subtype_trace_pushforward in eTrace.
have eA : [set x : UT | W (set_val x)] `&` (set_val @^-1` A) =
    (set_val @^-1` A : set UT).
  apply/seteqP; split=> x; first by move=> [].
  by move=> hx; split; [apply: hAW|].
rewrite !current_open_ambient_variation_actual /measure_pushforward.
have e := congr1 (fun t => t (set_val @^-1` A)) eTrace.
by rewrite /measure_restrict !eA in e.
Qed.

End SubgraphCoreSectionOpenGermVariation.
