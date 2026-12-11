(** Federer (1969), 4.1.31(2), pp. 389–390:
    on the open domain left after removing
    extraneous support, a relatively closed
    component has finite Hausdorff measure on
    compact subsets. Reuse the earlier compact
    submanifold rectifiability theorem; global finiteness
    on the original U is not assumed. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  InnerOwnNormTopology HomeomorphismUP HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanSubmanifoldUP
  CompactSubmanifoldRectifiable RectifiableSetUP HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [relatively_closed_submanifold_subset_compact_finite]:
    the finite local orientation integrals in
    the component proof of 4.1.31(2),
    pp. 389–390. Only the original
    local chart and actual relative closedness
    are used; the larger manifold need
    not be closed or have finite measure. *)
Theorem relatively_closed_submanifold_subset_compact_finite
    (R : realType) n m (B A O : set (R_n R n)) :
  @is_euclidean_submanifold R n m 1 B -> A `<=` B ->
  @closed (subspace (O : set (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n))))) A ->
  forall K : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))),
    compact K -> K `<=` O ->
    (@hausdorff_measure R (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) m (A `&` K) < +oo)%E.
Proof.
move=> hB hAB hRelative K hK hKO.
pose X := R_n R n.
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose IT := inner_metric_space (@euclidean_inner_productP R n).
have [F hF hEquation] := (@closed_subspaceP XT O A).1 hRelative.
have hSame : A `&` K = K `&` F.
  apply/seteqP; split=> x [hFirst hSecond].
  - split; first exact hSecond.
    have hIn : (F `&` O) x by rewrite hEquation; split; [exact hFirst | exact: hKO x hSecond].
    exact hIn.1.
  - have hIn : (A `&` O) x by rewrite -hEquation; split; [exact hSecond | exact: hKO x hFirst].
    by split; first exact hIn.1.
have hCompactNorm : @compact XT (A `&` K).
  rewrite hSame; exact: compact_closedI hK hF.
have hContinuous : continuous (fun x : XT => (x : IT)) :=
  homeomorphism_inverse_continuous (inner_own_norm_homeomorphism (@euclidean_inner_productP R n)).
have hCompactInner : @compact IT (A `&` K).
  have hImage : @compact IT ((fun x : XT => (x : IT)) @` (A `&` K)).
    apply: continuous_compact hCompactNorm.
    apply: continuous_subspaceT=> x; exact: hContinuous x.
  by rewrite image_id in hImage.
have hRect := @compact_submanifold_measure_rectifiable R n m 1 B (A `&` K)
  (leqnn 1) hB (fun x hx => hAB x hx.1) hCompactInner.
rewrite inner_own_norm_hausdorff; exact hRect.2.
Qed.
