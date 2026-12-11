(** Federer (1969), 4.1.31(2), p. 390:
    compare two local orientation currents
    on the same smaller manifold section.
    Reuse their actual open restrictions,
    preserving their original fields at
    every retained ambient point. Finiteness
    is required neither of the larger
    patches nor of their whole components. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms CurrentSpaces
  CurrentOpenRestriction EuclideanSubmanifoldUP SubmanifoldOpenRestriction
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationOpenRestriction SubmanifoldOrientationCurrentOpenRestriction
  SubmanifoldOrientationSetTransport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OrientationPatchRestriction.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables B W Q : set X.
Local Notation QT := [the topologicalType of set_type (Q : set XT)].
Variable eta : QT -> VT.
Variable P : @current_space R h2 n U hU m.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Hypothesis hW : @open XT W.
Hypothesis hBQ : B `&` W=Q.
Hypothesis hEta : @is_submanifold_orienting_field R h2 n m Q eta.
Hypothesis hP : @is_submanifold_orientation_current R h2 n m U hU Q eta P.
Variable O : set X.
Hypothesis hO : forall x, O x -> norm_domain_interior NX O x.
Hypothesis hOU : O `<=` U.
Hypothesis hOW : O `<=` W.
Local Notation A := (B `&` O).
Local Notation AT := [the topologicalType of set_type (A : set XT)].
Variable xi : AT -> VT.
Hypothesis hXi : forall (a : AT) (q : QT),
  set_val a=set_val q -> xi a=eta q.

(** Source for [submanifold_orientation_patch_restriction]:
    both the orienting field and
    actual current action restrict to
    B intersect O in the original
    overlap proof of 4.1.31(2),
    p. 390. The pointwise relation
    identifies the original fields, without
    choosing any value outside this section. *)
Theorem submanifold_orientation_patch_restriction :
  @is_submanifold_orienting_field R h2 n m A xi /\
  @is_submanifold_orientation_current R h2 n m O hO A xi
    (@current_open_restriction R h2 n m O U hO hU hOU P).
Proof.
have hOpen : @open XT O.
  rewrite openE=>x hx; exact: (@norm_domain_interior_neighbourhood
    R X NX hNX O x).1 (@hO x hx).
have hQ : @is_euclidean_submanifold R n m 1 Q.
  have h := @euclidean_submanifold_open_restriction R n m 1 B W hB hW.
  by rewrite hBQ in h.
have hIntersection : Q `&` O=A.
  rewrite -hBQ; apply/seteqP; split.
  - by move=>x [[hxB _] hxO]; split.
  - move=>x [hxB hxO]; split; last exact hxO.
    split; [exact hxB|exact: @hOW x hxO].
pose zeta := @submanifold_orientation_restriction R h2 n m Q O eta.
have hFields : forall
    (a : set_type ((Q `&` O) : set XT)) (b : AT),
    set_val a=set_val b -> zeta a=xi b.
  move=>a b hValue.
  exact: (esym (@hXi b
    (@submanifold_orientation_patch_inclusion R n Q O a)
    (esym hValue))).
have hOrient := @submanifold_orientation_restriction_laws R h2 n m Q O eta
  hOpen hEta.
have hAction := @submanifold_orientation_current_open_restriction R h2 n m
  U O hU hO hOU Q eta hQ hEta P hP.
split.
- exact: (@submanifold_orienting_field_set_transport R h2 n m (Q `&` O) A
    zeta xi hIntersection hFields hOrient).
- exact: (@submanifold_orientation_current_set_transport R h2 n m O hO
    (Q `&` O) A zeta xi
    (@current_open_restriction R h2 n m O U hO hU hOU P)
    hIntersection hFields hAction).
Qed.
End OrientationPatchRestriction.
