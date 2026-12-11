(** Federer (1969), 4.1.31(2), p. 390:
    the original compatible triples give
    one orienting field and one positive
    coefficient on a component meeting
    the current support. The current
    comparison holds on every original
    test in a neighbourhood of each
    component point. No whole-U integration
    premise is added to the locally flat current. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  CurrentCoefficientNorms CurrentSpaces CurrentEvaluation CurrentBoundary CurrentSupportGeometry
  CurrentOpenRestriction CurrentOpenRestrictionLocality FlatCurrentsUP
  EuclideanSubmanifoldUP SubmanifoldOpenRestriction SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationOpenRestriction
  SubmanifoldOrientationCurrentOpenRestriction SubmanifoldOrientationSetTransport
  SubmanifoldConstancyPatchUP SubmanifoldComponentConstancyUP
  SubmanifoldComponentPatchTopology SubmanifoldComponentPatchField
  SubmanifoldComponentPatchCover SubmanifoldComponentFieldGluing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ComponentCurrentGerm.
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
Local Notation I := (@submanifold_component_patch R h2 n j U hU B C T).
Local Notation base := (@component_patch_base R h2 n j U hU B C T).
Local Notation Q := (@component_patch_carrier R h2 n j U hU B C T).
Local Notation coefficient := (@component_patch_coefficient R h2 n j U hU B C T).
Local Notation eta := (fun i => @component_patch_field R h2 n j U hU B C T i).
Local Notation laws := (@component_patch_laws R h2 n j U hU B C T).
Local Notation P := (@component_patch_on_component R h2 n j U hU B a T).
Local Notation theta := (fun i => @component_patch_relative_field R h2 n j U hU B a T i).

(** Source for [submanifold_component_patches_give_germ]:
    the original support comparison follows
    pointwise from the class Omega,
    4.1.31(2), p. 390. The
    actual smaller-domain current is the
    original zero-extension transpose. Its
    integral action retains the glued
    field at every manifold point. *)
Theorem submanifold_component_patches_give_germ (r : R) (zeta : CT -> VT)
    (hLabels : forall i : I, coefficient i = r)
    (hFields : forall (i : I) (b : set_type (P i)),
      zeta (set_val b) = theta i b) :
  @is_submanifold_oriented_current_germ R h2 n m U hU C zeta T r.
Proof.
move=>b.
have [i hBase] := @submanifold_component_patch_at_point R h2 n j U hU B
  hBU hB a T hLocal hExtraneous hBoundary b.
have [W [hW [hWb [hWU [hBQ [S [hS hComparison]]]]]]] :=
  submanifold_constancy_patch_test_germ (laws i).
have hWPoint : W (set_val b) by rewrite -hBase.
pose hInterior := fun x (hx : W x)=>
  (@norm_domain_interior_neighbourhood R X NX hNX W x).2
    (open_nbhs_nbhs (conj hW hx)).
pose restriction := @current_open_restriction R h2 n m W U hInterior hU hWU.
have hQ : @is_euclidean_submanifold R n m 1 (Q i).
  have h := @euclidean_submanifold_open_restriction R n m 1 B W hB hW.
  by rewrite hBQ in h.
have hRestricted := @submanifold_orientation_current_open_restriction R h2 n m
  U W hU hInterior hWU (Q i) (eta i) hQ
  (submanifold_constancy_patch_orientation (laws i)) S hS.
have hCarrier : Q i `&` W = C `&` W.
  apply/seteqP; split.
  - move=>x [hxQ hxW]; split; last exact hxW.
    exact: (@submanifold_component_patch_inside R h2 n j U hU B a T i x hxQ).
  - move=>x [hxC hxW]; split; last exact hxW.
    rewrite -hBQ; split; last exact hxW.
    exact: (@connected_component_sub XT B a x hxC).
pose localField := @submanifold_orientation_restriction R h2 n m (Q i) W (eta i).
pose globalField := @submanifold_orientation_restriction R h2 n m C W zeta.
have hValues : forall
    (q : set_type ((Q i `&` W) : set XT))
    (c : set_type ((C `&` W) : set XT)),
    set_val q = set_val c -> localField q = globalField c.
  move=>q c hSame.
  pose c0 := @submanifold_orientation_patch_inclusion R n C W c.
  have hcQ : Q i (set_val c0).
    change (Q i (set_val c)); rewrite -hSame; exact (set_valP q).1.
  pose d : set_type (P i) := exist _ c0 (mem_set hcQ).
  pose q0 := @submanifold_orientation_patch_inclusion R n (Q i) W q.
  have hLift : @component_patch_relative_lift R h2 n j U hU B a T i d = q0.
    apply: val_inj; exact: esym hSame.
  have hGlobal := @hFields i d.
  change (zeta c0 = eta i
    (@component_patch_relative_lift R h2 n j U hU B a T i d)) in hGlobal.
  rewrite hLift in hGlobal.
  exact: esym hGlobal.
have hAction := @submanifold_orientation_current_set_transport R h2 n m W hInterior
  (Q i `&` W) (C `&` W) localField globalField
  (restriction S) hCarrier hValues hRestricted.
have hEqual : restriction T = r*:restriction S.
  apply: (@current_values_extensional R h2 n m W hInterior)=>phi.
  pose extension := @current_open_test_extension R h2 n m W U hInterior hU hWU.
  have hSupport : @current_test_support R h2 n m U hU (extension phi) `<=` W.
    rewrite (@CurrentOpenRestrictionLocality.current_open_test_extension_support
      R h2 n m W U hInterior hU hWU phi).
    by move=>x hx; exact hx.1.
  rewrite linearZ hom_scaleE !current_open_restriction_evaluation.
  by rewrite (hComparison (extension phi) hSupport) (hLabels i).
exists W,hInterior,hWU; split; first exact hW.
split; first exact hWPoint.
exists (restriction S); split; [exact hAction|exact hEqual].
Qed.

(** Source for [submanifold_component_orienting_germ_exists]:
    the original component C meeting
    spt T is orientable and has
    one positive constant multiplicity,
    4.1.31(2), p. 390. This
    supporting statement records the original
    local comparison without presupposing a
    whole-U orientation current of C. *)
Theorem submanifold_component_orienting_germ_exists
    (hMeet : exists x : X, C x /\ @current_support R h2 n U hU m T x) :
  exists r : R, exists zeta : CT -> VT,
    0 < r /\ @is_submanifold_orienting_field R h2 n m C zeta /\
    @is_submanifold_oriented_current_germ R h2 n m U hU C zeta T r.
Proof.
have hCover := @submanifold_component_patch_cover R h2 n j U hU B hBU hB a T
  hLocal hExtraneous hBoundary.
have hPositive := @submanifold_component_patch_positive_anchor R h2 n j U hU B
  hBU hB a T hLocal hExtraneous hBoundary hMeet.
have [r [zeta [hR [hOrientation [hLabels hFields]]]]] :=
  @submanifold_component_positive_field_gluing R h2 n j U hU B hBU hB a T
    hCover hPositive.
exists r,zeta; split; first exact hR.
split; first exact hOrientation.
exact: (@submanifold_component_patches_give_germ r zeta hLabels hFields).
Qed.
End ComponentCurrentGerm.
