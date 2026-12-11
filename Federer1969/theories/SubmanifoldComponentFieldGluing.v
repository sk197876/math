(** Federer (1969), 4.1.31(2), p. 390:
    a positive original local multiplicity
    is constant throughout a connected
    component. The compatible local fields
    form one continuous orienting field.
    Apply the preceding general open-cover
    gluing theorem to the actual class
    of all certified local triples. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading ExteriorNorm
  AssociatedSubspace CurrentCoefficientNorms CurrentSpaces EuclideanSubmanifoldUP
  SubmanifoldOrientationUP SubmanifoldConstancyPatchUP
  SubmanifoldComponentConstancyUP SubmanifoldComponentPatchTopology
  SubmanifoldComponentPatchField PositiveUnitFieldPatchGluing ConnectedSetType
  TangentConeUP TangentConeLocal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ComponentFieldGluing.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable B : set X.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Variable a : X.
Local Notation C := (@connected_component XT B a).
Local Notation CT := [the topologicalType of set_type (C : set XT)].
Variable T : @current_space R h2 n U hU m.
Local Notation I := (@submanifold_component_patch R h2 n j U hU B C T).
Local Notation base := (@component_patch_base R h2 n j U hU B C T).
Local Notation Q := (@component_patch_carrier R h2 n j U hU B C T).
Local Notation coefficient := (@component_patch_coefficient R h2 n j U hU B C T).
Local Notation eta := (fun i => @component_patch_field R h2 n j U hU B C T i).
Local Notation laws := (@component_patch_laws R h2 n j U hU B C T).
Local Notation P := (@component_patch_on_component R h2 n j U hU B a T).
Local Notation theta := (fun i => @component_patch_relative_field R h2 n j U hU B a T i).
Hypothesis hCover : forall c : CT, exists i : I, P i c.
Hypothesis hPositive : exists i : I, exists c : CT, P i c /\ 0 < coefficient i.

(** Source for [submanifold_component_positive_field_gluing]:
    the original class Omega equals
    its positive-coefficient subclass on C,
    and the printed union of
    its fields orients C, p. 390.
    The cover and positive anchor are
    explicit supporting inputs; the original
    local theorem and nonempty support
    intersection supply them separately.
    See Federer 4.1.31(2), p. 390. *)
Theorem submanifold_component_positive_field_gluing :
  exists r : R, exists zeta : CT -> VT,
    0 < r /\ @is_submanifold_orienting_field R h2 n m C zeta /\
    (forall i : I, coefficient i = r) /\
    forall (i : I) (b : set_type (P i)), zeta (set_val b) = theta i b.
Proof.
have hConnected := @connected_set_type XT C (@component_connected XT B a).
have hOpen := @component_patch_on_component_open R h2 n j U hU B a T.
have hNonnegative i := submanifold_constancy_patch_nonnegative (laws i).
have hContinuous := @component_patch_relative_field_continuous R h2 n j U hU B a T.
have hUnit := @component_patch_relative_field_unit_mass R h2 n j U hU B a T.
have hWeighted := @component_patch_relative_weighted_agreement R h2 n j
  U hU B a T hBU hB.
have [r [zeta [hR [hZeta [hMass hAgree]]]]] :=
  @positive_unit_field_patch_gluing R CT V VN hVN I P coefficient theta
    hConnected hOpen hCover hNonnegative hContinuous hUnit hWeighted hPositive.
have hOrientation : @is_submanifold_orienting_field R h2 n m C zeta.
  constructor; first exact: hZeta.
  - move=>c; have [i hc] := hCover c.
    pose b : set_type (P i) := exist _ c (mem_set hc).
    change (simple (zeta (set_val b))).
    rewrite (@hAgree i b).2.
    exact: submanifold_orienting_simple
      (submanifold_constancy_patch_orientation (laws i))
      (@component_patch_relative_lift R h2 n j U hU B a T i b).
  - move=>c; have [i hc] := hCover c.
    pose b : set_type (P i) := exist _ c (mem_set hc).
    change (EN (zeta (set_val b)) = 1).
    rewrite (@hAgree i b).2.
    exact: submanifold_orienting_unit
      (submanifold_constancy_patch_orientation (laws i))
      (@component_patch_relative_lift R h2 n j U hU B a T i b).
  - move=>c; have [i hc] := hCover c.
    pose b : set_type (P i) := exist _ c (mem_set hc).
    pose q := @component_patch_relative_lift R h2 n j U hU B a T i b.
    have [W [hW [hWb [hWU [hBQ [S [hS hComparison]]]]]]] :=
      submanifold_constancy_patch_test_germ (laws i).
    have hCarrier : C `&` W = Q i.
      apply/seteqP; split.
      + move=>x [hxC hxW]; rewrite -hBQ; split; last exact hxW.
        exact: (@connected_component_sub XT B a x hxC).
      + move=>x hxQ; split.
        * exact: (@submanifold_component_patch_inside R h2 n j U hU B a T i x hxQ).
        * have h : (B `&` W) x by rewrite hBQ.
          exact h.2.
    have hWc : W (set_val c).
      have h : (B `&` W) (set_val c) by rewrite hBQ.
      exact h.2.
    have hInterior : norm_domain_interior NX W (set_val c).
      exact: (@norm_domain_interior_neighbourhood R X NX hNX W (set_val c)).2
        (open_nbhs_nbhs (conj hW hWc)).
    have hTangent : norm_tangent_cone NX C (set_val c) =
        norm_tangent_cone NX (Q i) (set_val c).
      rewrite -hCarrier.
      exact: esym (@norm_tangent_open_restriction R X NX C W (set_val c) hInterior).
    have hValue : zeta c = eta i q := (@hAgree i b).2.
    rewrite hTangent hValue.
    exact: submanifold_orienting_tangent
      (submanifold_constancy_patch_orientation (laws i)) q.
have hLabels i : coefficient i = r.
  pose b : set_type (P i) := exist _ (base i)
    (mem_set (submanifold_constancy_patch_point (laws i))).
  exact: (@hAgree i b).1.
exists r,zeta; split; first exact hR.
split; first exact hOrientation.
split; first exact hLabels.
move=>i b; exact: (@hAgree i b).2.
Qed.
End ComponentFieldGluing.
