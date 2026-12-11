(** Federer (1969), 4.1.28(5), p. 385:
    expose only the original ambient variation and
    its independent set-value laws. Its proved
    image-measure witness remains hidden. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  CurrentOpenAmbientVariationUP CurrentOpenAmbientVariationExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Module Type CurrentOpenAmbientVariationSignature.
(** Source for [value]: the original ||T|| in 4.1.28(5), p. 385. *)
Parameter value : forall (R : realType) (h2 : (1+1 : R) != 0) (n m : nat)
  (U : set (R_n R n))
  (hU : forall x, U x -> norm_domain_interior
    (inner_norm (@euclidean_inner_productP R n)) U x)
  (T : @current_space R h2 n U hU m)
  (hT : @is_integration_representable_current R h2 n m U hU T),
  set (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) -> \bar R.
(** Source for [laws]: its independent original set values, 4.1.28(5), p. 385. *)
Parameter laws : forall R h2 n m U hU T hT,
  @is_current_open_ambient_variation R h2 n m U hU T hT
    (@value R h2 n m U hU T hT).
End CurrentOpenAmbientVariationSignature.

Module CurrentOpenAmbientVariation : CurrentOpenAmbientVariationSignature.
(** Source for [value]: choose the independently proved original variation, p. 385.
    See Federer 4.1.28(5), p. 385. *)
Definition value (R : realType) (h2 : (1+1 : R) != 0) n m U hU T hT :=
  projT1 (cid (@current_open_ambient_variation_exists R h2 n m U hU T hT)).
(** Source for [laws]: the hidden witness satisfies exactly the original laws, p. 385.
    See Federer 4.1.28(5), p. 385. *)
Lemma laws R h2 n m U hU T hT :
  @is_current_open_ambient_variation R h2 n m U hU T hT
    (@value R h2 n m U hU T hT).
Proof. exact: projT2 (cid (@current_open_ambient_variation_exists R h2 n m U hU T hT)). Qed.
End CurrentOpenAmbientVariation.
