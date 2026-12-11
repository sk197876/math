(** Federer (1969), 4.1.31(2), pp. 389–390:
    the relatively closed extraneous support
    can be removed before the local
    component comparisons. The resulting actual
    open set contains every original point
    of B and has no current support
    outside B. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_extraneous_support_open_domain]:
    the neighbourhood choice T intersect
    spt Gamma contained in B in
    the proof of 4.1.31(2), p. 389.
    Relative closedness concerns only the
    extraneous support, as in the original. *)
Theorem current_extraneous_support_open_domain
    (R : realType) (h2 : (1+1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n)) (T : @current_space R h2 n U hU m) :
  @closed (subspace (U : set (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)))))
    (@current_support R h2 n U hU m T `\` B) ->
  @open (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (U `\` (@current_support R h2 n U hU m T `\` B)).
Proof.
move=> hRelative.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose support := @current_support R h2 n U hU m T.
have [F hF hEquation] := (@closed_subspaceP XT U (support `\` B)).1 hRelative.
have hOpenU : @open XT U.
  rewrite openE=> x hX.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX U x).1 (@hU x hX).
have hSame : U `\` (support `\` B) = U `\` F.
  apply/seteqP; split=> x [hUx hNot].
  - split; first exact hUx.
    move=> hFx; apply: hNot.
    have hBad : ((support `\` B) `&` U) x by rewrite -hEquation; split.
    exact hBad.1.
  - split; first exact hUx.
    move=> hBad; apply: hNot.
    have hIn : (F `&` U) x by rewrite hEquation; split.
    exact hIn.1.
rewrite hSame; exact: openI hOpenU (closed_openC hF).
Qed.
