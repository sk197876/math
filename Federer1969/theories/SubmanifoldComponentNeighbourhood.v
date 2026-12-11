(** Federer (1969), 4.1.31(2), p. 390:
    the components of B inherit its
    local connected orienting patches. Use
    the original convex coordinate systems of
    3.1.19(4), p. 231, so no
    separate path connectedness hypothesis is added. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology NormClassZeroTopology NormRegularity
  InnerNorm InnerConvex NormConvexConnected HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanSubmanifoldUP
  SubmanifoldChartsUP SubmanifoldStraighteningCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [submanifold_component_neighbourhood]:
    the relatively open local component
    Q used in 4.1.31(2),
    p. 390. Every point of
    the original component has an
    ambient neighbourhood whose entire B
    section stays in that component. *)
Theorem submanifold_component_neighbourhood (R : realType) n m k
    (B : set (R_n R n)) a b :
  @is_euclidean_submanifold R n m k B ->
  @connected_component (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n))) B a b ->
  exists O : set (R_n R n),
    @open (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) O /\
    O b /\ forall x, O x ->
      (B x <-> @connected_component (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n))) B a x).
Proof.
move=> hB hCb.
pose X := R_n R n.
pose Y := R_n R m.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose NY := inner_norm (@euclidean_inner_productP R m).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose hNY := inner_norm_real_norm (@euclidean_inner_productP R m).
pose XT := real_norm_metric_space hNX.
pose YT := real_norm_metric_space hNY.
pose C := @connected_component XT B a.
have hBb : B b := @connected_component_sub XT B a b hCb.
have [T [V [phi [psi [hTb [hConvex [hPhi [hPsi [hPhiV [hPsiT [hImage hCancel]]]]]]]]]]] :=
  @submanifold_convex_coordinates R n m k B hB b hBb.
have hMember : T b.
  have hNear := (@norm_domain_interior_neighbourhood R X NX hNX T b).1 hTb.
  exact: nbhs_singleton hNear.
have hContinuous : {within (V : set YT), continuous (psi : YT -> XT)}.
  apply: continuous_in_subspaceT=> y /asboolP hY.
  exact: (@norm_class_zero_continuous_at R Y X NY NX hNY hNX V psi y
    (norm_class_continuous hPsi) hY).
have hConnected : @connected XT (psi @` V).
  exact: connected_continuous_connected
    (@norm_inner_convex_connected R Y NY hNY V hConvex) hContinuous.
have hImageB : psi @` V `<=` B.
  move=> x hX; rewrite hImage in hX; exact hX.1.
have hImageBPoint : (psi @` V) b by rewrite hImage; split.
have hImageC : psi @` V `<=` C.
  rewrite /C (@same_connected_component XT B a b hCb).
  exact: (@connected_component_max XT B (psi @` V) b
    hImageBPoint hImageB hConnected).
have hOpen : @open XT T.
  exact: (@norm_class_zero_domain_open R X Y NX NY hNX T phi
    (norm_class_continuous hPhi)).
exists T; split; first exact hOpen.
split; first exact hMember.
move=> x hTx; split.
- move=> hBx; apply: hImageC; rewrite hImage; by split.
- exact: (@connected_component_sub XT B a x).
Qed.
