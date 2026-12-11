(** Federer (1969), 4.1.31(2), p. 389:
    express the component comparison with
    the actual whole-domain orientation current
    whenever that current has the
    independently specified original Hausdorff action.
    The local theorem supplies the scalar;
    the exact support equivalence supplies
    the literal printed conclusion. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentSupportGeometry CurrentBoundary
  FlatCurrentsUP EuclideanSubmanifoldUP EuclideanSubmanifoldComponents
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldComponentConstancyUP SubmanifoldComponentLocalConstancy
  SubmanifoldOrientedGermSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GlobalComponentComparison.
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
Variable T : @current_space R h2 n U hU m.
Hypothesis hLocal : @is_locally_flat_current R h2 n m U hU T.
Hypothesis hExtraneous : @closed (subspace (U : set XT))
  (@current_support R h2 n U hU m T `\` B).
Hypothesis hBoundary : @current_support R h2 n U hU j
  (@current_boundary R h2 n j U hU T) `<=` U `\` B.
Hypothesis hMeet : exists x : X, C x /\ @current_support R h2 n U hU m T x.

(** Source for [submanifold_component_global_comparison]:
    the original support exclusion on U,
    4.1.31(2), p. 389, for
    every actual orientation current with
    the stated original integral action.
    No mass, normality or representation
    premise is imposed on T; this
    comparison does not itself construct P. *)
Theorem submanifold_component_global_comparison
    (eta : set_type (C : set XT)->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (hEta : @is_submanifold_orienting_field R h2 n m C eta)
    (P : @current_space R h2 n U hU m)
    (hP : @is_submanifold_orientation_current R h2 n m U hU C eta P) :
  exists r : R, r != 0 /\
    @current_support R h2 n U hU m (T-r*:P) `<=` U `\` C.
Proof.
have [_ [_ hAll]] := @submanifold_component_local_constancy R h2 n j U hU B
  hBU hB a T hLocal hExtraneous hBoundary hMeet.
have [r [hR hGerm]] := hAll eta hEta.
have hCU : C `<=` U.
  move=>x hx; exact: (@hBU x (@connected_component_sub XT B a x hx)).
have hC := @euclidean_submanifold_component R n m 1 B a hB.
exists r; split; first exact hR.
exact: (@submanifold_oriented_germ_support_iff R h2 n m U hU C hCU hC eta hEta
  T P hP r).1 hGerm.
Qed.
End GlobalComponentComparison.
