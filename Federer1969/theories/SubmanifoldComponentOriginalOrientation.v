(** Federer (1969), 4.1.31(2), p. 390:
    when the original locally flat current
    T is representable by integration,
    its ACTUAL normalized partial orientation
    restricted to the component C orients C.
    All original local hypotheses are retained;
    no whole-component Hausdorff finiteness,
    normality or global finite mass is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import Hom ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentDomain CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion CurrentOrientationSealed FlatCurrentsUP
  EuclideanSubmanifoldUP EuclideanSubmanifoldComponents
  SubmanifoldOrientationUP SubmanifoldComponentCurrentGerm
  SubmanifoldOrientedGermOriginalOrientation SubmanifoldPartialOrientationUP
  OpenSubtypeTraceMeasure PartialFunctionUP PartialFunctionPrecomposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ComponentOriginalOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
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
Hypothesis hExtraneous : @closed (subspace_topology.subspace (U : set XT))
  (@current_support R h2 n U hU m T `\` B).
Hypothesis hBoundary : @current_support R h2 n U hU j
  (@current_boundary R h2 n j U hU T) `<=` U `\` B.
Hypothesis hMeet : exists x : X, C x /\ @current_support R h2 n U hU m T x.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Let hCU : C `<=` U :=
  fun x hx => @hBU x (@connected_component_sub XT B a x hx).

(** Source for [submanifold_component_original_orientation]:
    the representability postscript in
    4.1.31(2), p. 390, applies
    to the ORIGINAL maximal normalized
    partial orientation, including its actual
    all-point domain. The earlier local
    positive germ and compact chart
    prove the required ball limits. *)
Theorem submanifold_component_original_orientation :
  @is_partial_submanifold_orienting_field R h2 n m C
    (partial_function_precompose (@open_subtype_inclusion XT C U hCU)
      (@CurrentOrientation.value R h2 n m U hU T hT)).
Proof.
have hC := @euclidean_submanifold_component R n m 1 B a hB.
have [r [zeta [hR [hZeta hGerm]]]] :=
  @submanifold_component_orienting_germ_exists R h2 n j U hU B hBU hB a
    T hLocal hExtraneous hBoundary hMeet.
exists zeta; split; first exact hZeta.
move=> b v.
have hGraph := @submanifold_oriented_germ_original_orientation R h2 n m U hU C
  hCU hC zeta hZeta T hT r hR hGerm b.
split.
- move=> hV; exact: partial_function_single_valued hV hGraph.
- move=> ->; exact hGraph.
Qed.

(** Source for [submanifold_component_original_orientation_domain]:
    every original component point lies
    in the ACTUAL ball-limit domain,
    the precise pointwise consequence in
    4.1.31(2), p. 390. *)
Theorem submanifold_component_original_orientation_domain
    (b : set_type (C : set XT)) :
  partial_function_domain (@CurrentOrientation.value R h2 n m U hU T hT)
    (@open_subtype_inclusion XT C U hCU b).
Proof.
exact: (@partial_submanifold_orientation_everywhere_defined R h2 n m C
  (partial_function_precompose (@open_subtype_inclusion XT C U hCU)
    (@CurrentOrientation.value R h2 n m U hU T hT))
  submanifold_component_original_orientation b).
Qed.
End ComponentOriginalOrientation.
