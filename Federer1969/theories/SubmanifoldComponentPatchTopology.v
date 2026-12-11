(** Federer (1969), 4.1.31(2), p. 390:
    each connected local triple through
    a point of C lies in C.
    Its carrier is open on the
    actual relative point type of C.
    Reuse component maximality and the
    original ambient neighbourhood in the
    triple's independent comparison law. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces SubmanifoldConstancyPatchUP
  SubmanifoldComponentConstancyUP IsotropyGroupTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ComponentPatchTopology.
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
Variable a : X.
Local Notation C := (@connected_component XT B a).
Local Notation CT := [the topologicalType of set_type (C : set XT)].
Variable T : @current_space R h2 n U hU m.
Local Notation I := (@submanifold_component_patch R h2 n j U hU B C T).
Local Notation base := (@component_patch_base R h2 n j U hU B C T).
Local Notation Q := (@component_patch_carrier R h2 n j U hU B C T).
Local Notation laws := (@component_patch_laws R h2 n j U hU B C T).

(** Source for [submanifold_component_patch_inside]: the
    original local Q belongs to
    its whole component C in
    the union on p. 390.
    The proof needs neither an
    ambiently closed B nor a
    finite Hausdorff measure of C.
    See Federer 4.1.31(2), p. 390. *)
Theorem submanifold_component_patch_inside (i : I) : Q i `<=` C.
Proof.
have hAt := submanifold_constancy_patch_point (laws i).
have hSubset := submanifold_constancy_patch_subset (laws i).
have hConnected := submanifold_constancy_patch_connected (laws i).
have hLocal := @connected_component_max XT B (Q i) (set_val (base i))
  hAt hSubset hConnected.
move=>x hx.
exact: (@connected_component_trans XT B (set_val (base i)) a x
  (set_valP (base i)) (@hLocal x hx)).
Qed.

(** Source for [component_patch_on_component]: the
    original Q as a subset of
    C's actual relative point space,
    in the component union of
    4.1.31(2), p. 390. *)
Definition component_patch_on_component (i : I) : set CT :=
  [set c | Q i (set_val c)].

(** Source for [component_patch_on_component_open]: the
    local carriers in the original
    patching argument are open in C,
    p. 390. Their original ambient
    open neighbourhoods give this conclusion
    directly by the relative topology.
    See Federer 4.1.31(2), p. 390. *)
Theorem component_patch_on_component_open (i : I) :
  @open CT (component_patch_on_component i).
Proof.
have [W [hW [hWb [hWU [hBQ [P [hP hAgree]]]]]]] :=
  submanifold_constancy_patch_test_germ (laws i).
have hEqual : component_patch_on_component i=(set_val @^-1` W).
  apply: funext=>c; apply: propext; split.
  - move=>hc; have h : (B `&` W) (set_val c) by rewrite hBQ.
    exact h.2.
  - move=>hc; change (Q i (set_val c)); rewrite -hBQ.
    split; last exact hc.
    exact: (@connected_component_sub XT B a (set_val c) (set_valP c)).
rewrite hEqual.
exact: ((@continuousP CT XT set_val).1 (@set_type_val_continuous XT C) W hW).
Qed.
End ComponentPatchTopology.
