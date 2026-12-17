(** Federer (1969), 4.3.18, p. 459. Taking a restriction to
    an invariant Borel set preserves invariance of the current,
    by the pushforward and restriction identity of 4.1.7, p. 359. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormRegularity
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion CurrentProperSupport
  CurrentProperSupportDomain CurrentPushforwardSealed CurrentPushforwardCongruence
  CurrentPushforwardVariation CurrentBorelRestrictionWitnesses
  CurrentMeasurableRestriction CurrentMeasurableRestrictionWhole CurrentSliceFlatLength
  CurrentSlicesUP NormalisedCurrentSealed MeasureUP TopologicalBorel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentInvariantBorelCut.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation UT := (current_domain R n U).
Local Notation Rep := (@is_integration_representable_current R h2 n m U hU).
Variable f : X -> X.
Hypothesis hImage : forall x, U x -> U (f x).
Hypothesis hf : norm_class_all_orders hN hN U f.
Hypothesis hProper : forall P : C, @is_current_proper_on_support R h2 n n m U hU U P f hImage.
Local Definition forward_image (Q : C) : C :=
  @CurrentPushforward.value R h2 n n m U U hU hU Q f hImage hf (@hProper Q).
Local Notation Img := forward_image.
Local Notation mu P hP := (@NormalisedCurrent.measure R h2 n m U hU P hP).
Local Notation cut P hP A hA := (@current_measurable_restriction R h2 n m U hU P hP A hA).
Variable P : C.
Hypothesis hP : Rep P.
Variable B : set UT.
Hypothesis hB : borel_set B.
Local Notation F := (@current_map_on_domain R n n U U f hImage).
Local Notation A := (F @^-1` B).
Local Notation hB0 := (@current_slice_borel_set_measurable R h2 n U hU m P hP B hB).

(** Source for [current_invariant_borel_cut]: the invariance of
    the time-zero trace in Federer 4.3.18, p. 459, after applying
    the original Borel restriction law. *)
Lemma current_invariant_borel_cut : A = B -> Img P = P ->
  Img (cut P hP B hB0) = cut P hP B hB0.
Proof.
move=> eA eP.
have hA : measure_measurable (mu P hP) A by rewrite eA; exact hB0.
pose hIP := @current_pushforward_representable R h2 n n m U U hU hU P hP f hImage hf (@hProper P).
pose hB1 := @current_slice_borel_set_measurable R h2 n U hU m (Img P) hIP B hB.
have eCut := @current_measurable_restriction_set_congruence R h2 n m U hU P hP A B hA hB0 eA.
have hCov := @current_pushforward_borel_restriction_witnesses R h2 n n m U U hU hU
  P hP f hImage hf (@hProper P) B hB hA hB1 (@hProper (cut P hP A hA)).
have hEq := @current_measurable_restriction_congruence R h2 n m U hU B (Img P) P hIP hP hB1 hB0 eP.
have eImage := @current_pushforward_current_congruence R h2 n n m U U hU hU f hImage hf
  (cut P hP B hB0) (cut P hP A hA) (@hProper _) (@hProper _) (esym eCut).
exact: (eq_trans eImage (eq_trans hCov hEq)).
Qed.
End CurrentInvariantBorelCut.
