(** Federer (1969), 4.1.31(2), pp. 389–390:
    a component meeting the support
    of the original locally flat
    current is orientable. Each of
    its orientations gives one real
    constant and the original local
    current comparison. The actual global
    support formulation, when an oriented
    current on U is defined, is
    derived separately from these neighbourhood germs. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentBoundary CurrentSupportGeometry
  FlatCurrentsUP EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationConnected SubmanifoldComponentConstancyUP
  SubmanifoldComponentPatchCover SubmanifoldComponentFieldGluing
  SubmanifoldComponentCurrentGerm SubmanifoldComponentSupport
  SubmanifoldOrientedGermSign.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ComponentLocalConstancy.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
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
Hypothesis hMeet : exists x : X, C x /\ @current_support R h2 n U hU m T x.

(** Source for [submanifold_component_positive_constancy]:
    the positive r and the original
    union of local orienting fields,
    4.1.31(2), p. 390. The
    component lies in the current's
    actual support, and every original
    local test has the prescribed action. *)
Theorem submanifold_component_positive_constancy :
  exists r : R, exists zeta : CT -> VT,
    0 < r /\ @is_submanifold_orienting_field R h2 n m C zeta /\
    (C `<=` @current_support R h2 n U hU m T) /\
    @is_submanifold_oriented_current_germ R h2 n m U hU C zeta T r.
Proof.
have hCover := @submanifold_component_patch_cover R h2 n j U hU B hBU hB a T
  hLocal hExtraneous hBoundary.
have hPositive := @submanifold_component_patch_positive_anchor R h2 n j U hU B
  hBU hB a T hLocal hExtraneous hBoundary hMeet.
have [r [zeta [hR [hOrientation [hLabels hFields]]]]] :=
  @submanifold_component_positive_field_gluing R h2 n j U hU B hBU hB a T
    hCover hPositive.
have hSupport := @submanifold_positive_component_support R h2 n j U hU B
  hBU hB a T r hR hLabels.
have hGerm := @submanifold_component_patches_give_germ R h2 n j U hU B hBU hB a T
  hLocal hExtraneous hBoundary r zeta hLabels hFields.
exists r,zeta; split; first exact hR.
split; first exact hOrientation.
split; [exact hSupport|exact hGerm].
Qed.

(** Source for [submanifold_component_local_constancy]:
    C is orientable and every
    orienting field gives a real
    coefficient in 4.1.31(2),
    p. 389. The coefficient is
    nonzero under the original support-meeting
    assumption; the book only asks that
    it be real. No measure representation
    or whole-U mass hypothesis is added. *)
Theorem submanifold_component_local_constancy :
  (exists zeta : CT -> VT, @is_submanifold_orienting_field R h2 n m C zeta) /\
  (C `<=` @current_support R h2 n U hU m T) /\
  forall eta : CT -> VT, @is_submanifold_orienting_field R h2 n m C eta ->
    exists r : R, r != 0 /\
      @is_submanifold_oriented_current_germ R h2 n m U hU C eta T r.
Proof.
have [r [zeta [hR [hZeta [hSupport hGerm]]]]] :=
  submanifold_component_positive_constancy.
split; first by exists zeta.
split; first exact hSupport.
move=>eta hEta.
have [hSame|hOpposite] := @submanifold_orientations_at_most_two R h2 n m C
  zeta eta hZeta hEta (@component_connected XT B a).
- exists r; split; first exact: lt0r_neq0 hR.
  by rewrite hSame.
- exists (-r); split; first by rewrite oppr_eq0 (gt_eqF hR).
  rewrite hOpposite.
  exact: (@submanifold_oriented_current_germ_opposite R h2 n m U hU C zeta T r hGerm).
Qed.
End ComponentLocalConstancy.
