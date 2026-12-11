(** Federer (1969), 4.1.31(2), pp. 389–390:
    the neighbourhood comparison is the
    printed support exclusion whenever the
    original oriented Hausdorff current is
    defined on U. This equivalence
    uses the actual support of open
    restriction and uniqueness of the original
    integral action, with no representation
    or mass premise on T. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms
  CurrentSpaces CurrentEvaluation CurrentSupportGeometry CurrentSupportAgreement
  CurrentOpenRestriction CurrentOpenRestrictionLocality CurrentOpenRestrictionSupport
  SmoothCompactSet EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationOpenRestriction
  SubmanifoldOrientationCurrentOpenRestriction SubmanifoldOrientationIntegralLaws
  SubmanifoldComponentConstancyUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OrientedGermSupport.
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
Variable C : set X.
Hypothesis hCU : C `<=` U.
Hypothesis hC : @is_euclidean_submanifold R n m 1 C.
Variable zeta : set_type (C : set XT) -> VT.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m C zeta.
Variables T P : @current_space R h2 n U hU m.
Hypothesis hP : @is_submanifold_orientation_current R h2 n m U hU C zeta P.

(** Source for [submanifold_oriented_germ_support_iff]:
    spt[T-r(H^m restricted to C) wedge
    zeta] is contained in U minus C
    exactly when the original local
    comparisons hold at every point of C,
    4.1.31(2), p. 389. The
    actual current P is specified by
    that exact integral action. Its
    existence is not inferred from this
    supporting equivalence. *)
Theorem submanifold_oriented_germ_support_iff (r : R) :
  @is_submanifold_oriented_current_germ R h2 n m U hU C zeta T r <->
  @current_support R h2 n U hU m (T-r*:P) `<=` U `\` C.
Proof.
split.
- move=>hGerm x hx; split; first exact hx.1.
  move=>hxC.
  pose b : set_type (C : set XT) := exist _ x (mem_set hxC).
  have [O [hO [hOU [hOpen [hPoint [S [hS hEqual]]]]]]] := hGerm b.
  pose restriction := @current_open_restriction R h2 n m O U hO hU hOU.
  have hRestricted := @submanifold_orientation_current_open_restriction R h2 n m
    U O hU hO hOU C zeta hC hZeta P hP.
  have hUnique : S = restriction P :=
    @submanifold_orientation_current_unique R h2 n m O hO (C `&` O)
      (@submanifold_orientation_restriction R h2 n m C O zeta)
      S (restriction P) hS hRestricted.
  have hZero : restriction (T-r*:P) = 0.
    rewrite linearB linearZ.
    change (restriction T - r *: restriction P = 0).
    change (restriction T = r *: S) in hEqual.
    by rewrite hEqual hUnique subrr.
  have hSupport := @current_open_restriction_support R h2 n m O U hO hU hOU
    (T-r*:P).
  have hAt : @current_support R h2 n O hO m (restriction (T-r*:P)) x.
    rewrite hSupport; split; [exact hPoint|exact hx].
  rewrite hZero in hAt.
  pose Empty := @smooth_compact_empty R X NX hNX O.
  exact: (@current_support_zero_subset R h2 n m O hO Empty x hAt).
- move=>hSupport b.
  have hbU : U (set_val b) := @hCU (set_val b) (set_valP b).
  have hOutside : ~@current_support R h2 n U hU m (T-r*:P) (set_val b).
    move=>hx; exact: (hSupport (set_val b) hx).2 (set_valP b).
  have [O [hOpen [hPoint [hOU hAgreement]]]] :=
    @current_agreement_near_point R h2 n m U hU T (r*:P) (set_val b) hbU hOutside.
  pose hO := fun x (hx : O x)=>
    (@norm_domain_interior_neighbourhood R X NX hNX O x).2
      (open_nbhs_nbhs (conj hOpen hx)).
  pose restriction := @current_open_restriction R h2 n m O U hO hU hOU.
  have hAction := @submanifold_orientation_current_open_restriction R h2 n m
    U O hU hO hOU C zeta hC hZeta P hP.
  have hEqual : restriction T = r*:restriction P.
    apply: (@current_values_extensional R h2 n m O hO)=>phi.
    pose extension := @current_open_test_extension R h2 n m O U hO hU hOU.
    have hPhi : @current_test_support R h2 n m U hU (extension phi) `<=` O.
      rewrite (@CurrentOpenRestrictionLocality.current_open_test_extension_support
        R h2 n m O U hO hU hOU phi).
      by move=>x hx; exact hx.1.
    have h := hAgreement (extension phi) hPhi.
    rewrite linearZ hom_scaleE in h.
    rewrite linearZ hom_scaleE !current_open_restriction_evaluation.
    exact h.
  exists O,hO,hOU; split; first exact hOpen.
  split; first exact hPoint.
  exists (restriction P); split; [exact hAction|exact hEqual].
Qed.
End OrientedGermSupport.
