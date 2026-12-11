(** Federer (1969), 4.1.31(2), p. 390:
    each component of the original class-one
    submanifold is itself a submanifold of
    the same dimension and class. Its
    relative openness follows from the original
    connected coordinate neighbourhoods. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanSubmanifoldUP
  SubmanifoldStraighteningLocalAgreement SubmanifoldComponentNeighbourhood.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [euclidean_submanifold_component]: the
    component C in 4.1.31(2),
    p. 390, inherits the original
    local straightenings. Empty components and
    dimension zero require no chosen point. *)
Theorem euclidean_submanifold_component (R : realType) n m k
    (B : set (R_n R n)) a :
  @is_euclidean_submanifold R n m k B ->
  @is_euclidean_submanifold R n m k
    (@connected_component (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) B a).
Proof.
move=> hB b hCb.
pose XT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)).
pose C := @connected_component XT B a.
have hBb := @connected_component_sub XT B a b hCb.
have [O [hO [hOb hLocal]]] := @submanifold_component_neighbourhood R n m k B a b hB hCb.
have [T [D [sigma [tau [Z hChart]]]]] := hB b hBb.
exact: (@submanifold_straightening_local_agreement R n m k
  C B O T D b sigma tau Z hChart hO hOb
  (fun x hx => iff_sym (hLocal x hx))).
Qed.

(** Source for [euclidean_submanifold_component_relatively_open]:
    the relative openness used to patch
    orienting fields on C in
    4.1.31(2), p. 390. The
    union retains all admissible ambient
    coordinate neighbourhoods, with no selected atlas. *)
Theorem euclidean_submanifold_component_relatively_open
    (R : realType) n m k (B : set (R_n R n)) a :
  @is_euclidean_submanifold R n m k B ->
  @relatively_open_set (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n))) B
    (@connected_component (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) B a).
Proof.
move=> hB.
pose X := R_n R n.
pose XT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)).
pose C := @connected_component XT B a.
pose Good := [set O : set XT | open O /\ B `&` O `<=` C].
pose W := \bigcup_(O in Good) O.
have hOpen : @open XT W.
  apply: bigcup_open=> O hO; exact hO.1.
exists W; split; first exact hOpen.
apply/seteqP; split=> x hX.
- have hBx := @connected_component_sub XT B a x hX.
  have [O [hO [hOx hLocal]]] := @submanifold_component_neighbourhood R n m k B a x hB hX.
  split; first exact hBx.
  exists O; last exact hOx.
  split; first exact hO.
  move=> y [hBy hOy]; exact: (hLocal y hOy).1 hBy.
- have [hBx [O [hO hInside] hOx]] := hX.
  exact: hInside x (conj hBx hOx).
Qed.
