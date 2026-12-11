(** Federer (1969), 4.1.28(5), p. 385:
    existence of the original variation on the
    ambient Euclidean space follows from the already
    specified image measure of 2.1.2. The
    implementation is used only in this existence
    proof, before the ambient value is sealed. *)
From mathcomp Require Import functions all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion NormalisedCurrentSealed
  MeasurePushforward CurrentOpenAmbientVariationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [current_open_ambient_variation_exists]:
    the ambient copy of the original ||T||
    in 4.1.28(5), p. 385, exists on
    every original open U, including empty U.
    No compactness or finite-total-mass premise is
    needed for the set-value specification. *)
Theorem current_open_ambient_variation_exists (R : realType)
    (h2 : (1+1 : R) != 0) n m U hU T hT :
  exists gamma, @is_current_open_ambient_variation R h2 n m U hU T hT gamma.
Proof.
exists (measure_pushforward (@set_val _ U)
  (@NormalisedCurrent.measure R h2 n m U hU T hT)).
by move=> A.
Qed.
