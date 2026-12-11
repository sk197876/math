(** General topology supporting Federer (1969),
    4.1.28, p. 385: the Hausdorff carrier
    and current-density interfaces use two presentations
    of the same Euclidean norm topology.
    Transport the actual Radon measure along
    the existing identity homeomorphism, using
    the proved proper-image law of 2.2.17,
    p. 72. No measure is replaced. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerOwnNormTopology HomeomorphismUP FiniteNormEquivalence IsotropyGroupTopology
  ProperMapUP MeasureUP MeasurePushforward RadonMeasureUP RadonProperPushforward.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [euclidean_radon_norm_presentation]: supporting
    compatibility for the original carrier measure
    in 4.1.28, p. 385. The inner-product
    metric and its norm metric have
    the same actual points and distance.
    The identity is proper because its
    inverse is continuous, so the previous
    Radon-image theorem applies. *)
Theorem euclidean_radon_norm_presentation (R : realType) n
    (mu : set (R_n R n) -> \bar R) :
  is_measure mu ->
  @is_radon_measure R (inner_metric_space (@euclidean_inner_productP R n)) mu ->
  @is_radon_measure R (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n))) mu.
Proof.
move=> hMu hRadon.
pose X := R_n R n.
pose B := @euclidean_inner_product R n.
pose hB := @euclidean_inner_productP R n.
pose NX := inner_norm hB.
pose hNX := inner_norm_real_norm hB.
pose IT := inner_metric_space hB.
pose NT := real_norm_metric_space hNX.
pose f := fun x : IT => (x : NT).
pose g := fun x : NT => (x : IT).
have hTopology := @inner_own_norm_homeomorphism R X B hB.
have hProper : @is_proper_map IT NT f.
  move=> K hK.
  have hCompact : @compact IT (g @` K).
    apply: continuous_compact hK.
    exact: continuous_subspaceT (homeomorphism_inverse_continuous hTopology).
  rewrite /g image_id in hCompact.
  exact: hCompact.
have hPush := @proper_continuous_radon_pushforward R IT NT mu hMu hRadon f
  (@metric_hausdorff R NT)
  (@finite_norm_locally_compact R X n (@coordinate_basis R n)
    (@coordinate_basisP R n) NX hNX)
  (homeomorphism_continuous hTopology) hProper.
have hEqual : measure_pushforward f mu = mu.
  by [].
by rewrite hEqual in hPush.
Qed.
