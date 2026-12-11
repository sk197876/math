(** Federer (1969), 4.1.32, p. 393: reuse the
    original Borel-pushforward restriction law of 4.1.7, p. 359,
    with arbitrary measurability and properness proofs. This
    adapter changes no current, measure, restricting set or map.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentProperSupportDomain
  Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentProperSupport CurrentPushforwardSealed
  CurrentPushforwardVariation CurrentPushforwardCongruence
  CurrentPushforwardBorelRestriction CurrentFormPullbackOnDomain
  CurrentMeasurableRestriction DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP TopologicalBorel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentBorelRestrictionWitnesses.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables v n m:nat.
Variables (U:set (R_n R v)) (V:set (R_n R n)).
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R v)) U x.
Hypothesis hV:forall x,V x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) V x.
Variable T:@current_space R h2 v U hU m.
Hypothesis hT:@is_integration_representable_current R h2 v m U hU T.
Variable f:R_n R v->R_n R n.
Hypothesis hImage:forall x,U x->V (f x).
Hypothesis hf:norm_class_all_orders
  (inner_norm_real_norm (@euclidean_inner_productP R v))
  (inner_norm_real_norm (@euclidean_inner_productP R n)) U f.
Hypothesis hp:@is_current_proper_on_support R h2 v n m U hU V T f hImage.
Local Notation S:=(@CurrentPushforward.value R h2 v n m U V
  hU hV T f hImage hf hp).
Local Notation hS:=(@current_pushforward_representable R h2 v n m
  U V hU hV T hT f hImage hf hp).
Variable B:set (current_domain R n V).
Hypothesis hB:borel_set B.
Local Notation A:=((@current_map_on_domain R v n U V f hImage) @^-1` B).
Hypothesis hAM:measure_measurable
  (@NormalisedCurrent.measure R h2 v m U hU T hT) A.
Hypothesis hBM:measure_measurable
  (@NormalisedCurrent.measure R h2 n m V hV S hS) B.
Local Notation RT:=(@current_measurable_restriction R h2 v m U hU T hT A hAM).
Hypothesis hProperRT:@is_current_proper_on_support R h2 v n m
  U hU V RT f hImage.

(** Source for [current_pushforward_borel_restriction_witnesses]:
    f#(T restricted f^-1(B))=(f#T) restricted B, exactly the old
    4.1.7 formula used in Federer 4.1.32, p. 393. Only proofs
    of the existing predicates are varied; no new mathematical
    premise is imposed on the map or current. *)
Theorem current_pushforward_borel_restriction_witnesses:
  @CurrentPushforward.value R h2 v n m U V hU hV
    RT f hImage hf hProperRT=
  @current_measurable_restriction R h2 n m V hV S hS B hBM.
Proof.
have hOld:=@current_pushforward_borel_restriction R h2 v n m
  U V hU hV T hT f hImage hf hp B hB.
set OldSource:=(@current_measurable_restriction R h2 v m
  U hU T hT A _) in hOld.
set OldTarget:=(@current_measurable_restriction R h2 n m
  V hV S hS B _) in hOld.
have hSource:RT=OldSource.
  apply: (f_equal (@current_measurable_restriction R h2 v m U hU T hT A)).
  exact: Prop_irrelevance.
have hTarget:OldTarget=
    @current_measurable_restriction R h2 n m V hV S hS B hBM.
  apply: (f_equal (@current_measurable_restriction R h2 n m V hV S hS B)).
  exact: Prop_irrelevance.
lazymatch type of hOld with
| ?oldImage = OldTarget =>
  have hImageEqual:
    @CurrentPushforward.value R h2 v n m U V hU hV
      RT f hImage hf hProperRT=oldImage;
  [apply:current_pushforward_current_congruence;exact:hSource
  |exact:(eq_trans hImageEqual (eq_trans hOld hTarget))]
end.
Qed.
End CurrentBorelRestrictionWitnesses.
