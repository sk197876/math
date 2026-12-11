(** Federer (1969), 4.1.31(1), pp.389–390:
    the original precompact coordinate chart
    gives one actual unsigned chart current
    whose signed action agrees with the
    oriented Hausdorff current near each
    manifold point. Its boundary misses
    that same open patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric InnerNormTopologyAdapters HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms
  CurrentSpaces EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP UnsignedCurrentChartGermUP
  SubmanifoldCompactChartUP SubmanifoldCompactChartExistence
  SubmanifoldCompactChartCurrent SubmanifoldCompactChartAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section SubmanifoldOrientationChartGerm.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Variable zeta : BT->real_norm_metric_space (@current_vector_mass_real_norm R h2 n m).
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1%N B.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
Variable T : @current_space R h2 n U hU m.
Hypothesis hAction : @is_submanifold_orientation_current R h2 n m U hU B zeta T.

(** Source for [submanifold_orientation_chart_germ_exists]:
    the common local chart in the
    original proof of 4.1.31(1). The
    actual current and its original action
    are the only current data. No
    global component finiteness, normality or
    properness premise is required.
    See Federer 4.1.31(1), pp. 389–390. *)
Theorem submanifold_orientation_chart_germ_exists b (hb : B b) :
  @is_signed_unsigned_current_chart_germ R h2 n j U hU T b.
Proof.
have [T0 [V0 [phi [psi [W [Z [c [r [Phi [F hPatch]]]]]]]]]] :=
  @submanifold_compact_coordinate_patch_exists R n m U hU B hBU hB b hb.
pose P := @submanifold_compact_chart_current R h2 n j U B hU b
  T0 V0 phi psi W Z c r Phi F hPatch.
have [s [hSign hAgree]] := @submanifold_compact_chart_agreement R h2 n j
  U B hU zeta hB hZeta b T0 V0 phi psi W Z c r Phi F hPatch T hAction.
exists W; split.
- exact: (@inner_norm_openP R X (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) W).1
    (compact_coordinate_target_open hPatch).
split; first exact: compact_coordinate_base hPatch.
split.
- exact (subset_trans (@subset_closure (inner_metric_space (@euclidean_inner_productP R n)) W)
    (compact_coordinate_target_closure_inside hPatch)).
exists s,P; split; first exact: hSign.
split.
- exact: (@submanifold_compact_chart_unsigned_current R h2 n j U B hU b
    T0 V0 phi psi W Z c r Phi F hPatch).
split; first exact: hAgree.
exact: (@submanifold_compact_chart_boundary_away R h2 n j U B hU b
  T0 V0 phi psi W Z c r Phi F hPatch).
Qed.
End SubmanifoldOrientationChartGerm.
