(** Federer (1969), 4.1.31(2), p. 390:
    the original local triples cover each
    connected component. A component meeting
    the support has a positive triple.
    Use the preceding local theorem at
    the specified point, rather than choose
    an additional family of patches. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentSupportGeometry CurrentBoundary
  FlatCurrentsUP EuclideanSubmanifoldUP SubmanifoldConstancyPatchUP
  SubmanifoldLocalConstancy SubmanifoldConstancyPatchPositive
  SubmanifoldComponentConstancyUP SubmanifoldComponentPatchTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ComponentPatchCover.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable B : set X.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Variable a : X.
Local Notation C := (@connected_component XT B a).
Local Notation CT := [the topologicalType of set_type (C : set XT)].
Variable T : @current_space R h2 n U hU m.
Hypothesis hLocal : @is_locally_flat_current R h2 n m U hU T.
Hypothesis hExtraneous : @closed (subspace (U : set XT))
  (@current_support R h2 n U hU m T `\` B).
Hypothesis hBoundary : @current_support R h2 n U hU j
  (@current_boundary R h2 n j U hU T) `<=` U `\` B.
Local Notation I := (@submanifold_component_patch R h2 n j U hU B C T).
Local Notation base := (@component_patch_base R h2 n j U hU B C T).
Local Notation coefficient := (@component_patch_coefficient R h2 n j U hU B C T).
Local Notation laws := (@component_patch_laws R h2 n j U hU B C T).
Local Notation P := (@component_patch_on_component R h2 n j U hU B a T).

(** Source for [submanifold_component_patch_at_point]:
    each point is contained in an
    original local triple, p. 390.
    Its retained base is that point,
    which also permits the positive
    coefficient conclusion at a support point.
    See Federer 4.1.31(2), p. 390. *)
Theorem submanifold_component_patch_at_point (c : CT) :
  exists i : I, base i = c.
Proof.
have hcB : B (set_val c).
  exact: (@connected_component_sub XT B a (set_val c) (set_valP c)).
have [Q [p [eta hPatch]]] := @submanifold_local_constancy_exists R h2 n j
  U hU B hBU hB T hLocal hExtraneous hBoundary (set_val c) hcB.
exists (@Build_submanifold_component_patch R h2 n j U hU B C T
  c Q p eta hPatch).
reflexivity.
Qed.

(** Source for [submanifold_component_patch_cover]:
    C is the union of the
    local Q in its original
    class Omega, 4.1.31(2), p. 390. *)
Theorem submanifold_component_patch_cover :
  forall c : CT, exists i : I, P i c.
Proof.
move=>c; have [i hBase] := submanifold_component_patch_at_point c.
exists i; change (component_patch_carrier i (set_val c)).
rewrite -hBase.
exact: submanifold_constancy_patch_point (laws i).
Qed.

(** Source for [submanifold_component_patch_positive_anchor]:
    the original assumption that C meets
    spt T supplies one positive local
    coefficient, 4.1.31(2), p. 390.
    Local flatness is used only through
    the original local existence theorem. *)
Theorem submanifold_component_patch_positive_anchor
    (hMeet : exists x : X, C x /\ @current_support R h2 n U hU m T x) :
  exists i : I, exists c : CT, P i c /\ 0 < coefficient i.
Proof.
have [x [hxC hxSupport]] := hMeet.
pose c : CT := exist _ x (mem_set hxC).
have [i hBase] := submanifold_component_patch_at_point c.
exists i,c; split.
- change (component_patch_carrier i (set_val c)); rewrite -hBase.
  exact: submanifold_constancy_patch_point (laws i).
- have hSupport : @current_support R h2 n U hU m T (set_val (base i)).
    by rewrite hBase.
  exact (@submanifold_constancy_patch_positive R h2 n j U hU B T
    (set_val (base i)) (component_patch_carrier i) (coefficient i)
    (@component_patch_field R h2 n j U hU B C T i) (laws i) hSupport).
Qed.
End ComponentPatchCover.
