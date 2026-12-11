(** Federer (1969), 4.2.29, pp. 434–435. A union of actual
    components is relatively open and relatively closed in
    the part of the regular manifold defining the union. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness
  EuclideanSubmanifoldUP EuclideanSubmanifoldComponents.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section SubmanifoldComponentsUnion.
Variable R : realType.
Variables n m k : nat.
Local Notation X := (R_n R n).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R n))).
Variables S I : set X.
Hypothesis hS : @is_euclidean_submanifold R n m k S.
Hypothesis hI : I `<=` S.
Local Notation C a := (@connected_component XT S a).
Local Notation B := (\bigcup_(a in I) C a).

(** Source for [submanifold_components_union_relatively_open]:
    the union defining the integration region in Federer 4.2.29,
    p. 434 is open relative to the original regular manifold. *)
Lemma submanifold_components_union_relatively_open :
  @relatively_open_set XT S B.
Proof.
pose P (O : set XT) := open O /\ S `&` O `<=` B.
pose V := \bigcup_(O in P) O.
exists V; split; first by apply: bigcup_open=> O hO; exact: hO.1.
apply/seteqP; split.
- move=> x [a ha hx].
  have hxS := @connected_component_sub XT S a x hx.
  have [O [hO e]] := @euclidean_submanifold_component_relatively_open
    R n m k S a hS.
  split; first exact hxS.
  exists O; last by move: hx; rewrite e; case.
  split; first exact hO.
  by move=> y hy; exists a=> //; rewrite e.
by move=> x [hxS [O [_ hOB] hxO]]; exact: hOB x (conj hxS hxO).
Qed.

(** Source for [submanifold_components_union_relative_closure]:
    points in the regular manifold in the closure of the
    selected components already belong to them. This is the
    boundary-support inclusion of Federer 4.2.29, p. 435. *)
Lemma submanifold_components_union_relative_closure :
  S `&` @closure XT B `<=` B.
Proof.
move=> x [hxS hxCl].
have [O [hO e]] := @euclidean_submanifold_component_relatively_open
  R n m k S x hS.
have hxO : O x.
  have h := @connected_component_refl XT S x hxS.
  by rewrite e in h; exact: h.2.
rewrite closureEnbhs in hxCl.
have [y [[a ha hy] hyO]] := hxCl B O (fun z hz => hz)
  (open_nbhs_nbhs (conj hO hxO)).
have hyS := @connected_component_sub XT S a y hy.
have hyCx : C x y by rewrite e; split.
have hxCy := @connected_component_sym XT S x y hyCx.
exists a=> //.
exact: (@connected_component_trans XT S y a x hy hxCy).
Qed.
End SubmanifoldComponentsUnion.
