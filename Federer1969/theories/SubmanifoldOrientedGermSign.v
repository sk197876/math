(** Federer (1969), 4.1.31(2), pp. 389–390:
    reversing the component orientation changes
    the scalar multiplicity's sign and
    leaves the actual local current
    comparison unchanged. Use the original
    linear integral action and current operations. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentOpenRestriction
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationOpenRestriction
  SubmanifoldOrientationActionScale SubmanifoldComponentConstancyUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_oriented_current_germ_opposite]:
    the same support comparison for
    the opposite original orientation in
    4.1.31(2), p. 389. The
    current on each neighbourhood is
    exactly the negative original current. *)
Theorem submanifold_oriented_current_germ_opposite
    (R : realType) (h2 : (1+1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (C : set (R_n R n))
    (zeta : set_type (C : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (T : @current_space R h2 n U hU m) (r : R) :
  @is_submanifold_oriented_current_germ R h2 n m U hU C zeta T r ->
  @is_submanifold_oriented_current_germ R h2 n m U hU C
    (fun c => -zeta c) T (-r).
Proof.
move=>hGerm b.
have [O [hO [hOU [hOpen [hPoint [P [hP hEqual]]]]]]] := hGerm b.
pose original := @submanifold_orientation_restriction R h2 n m C O zeta.
pose opposite := @submanifold_orientation_restriction R h2 n m C O (fun c=>-zeta c).
have hAction := @submanifold_orientation_current_action_scale R h2 n m O hO
  (C `&` O) original P (-1) hP.
have hFields : (fun q=>(-1:R)*:original q)=opposite.
  apply: funext=>q.
  by rewrite /original /opposite /submanifold_orientation_restriction scaleN1r.
rewrite hFields scaleN1r in hAction.
exists O,hO,hOU; split; first exact hOpen.
split; first exact hPoint.
exists (-P); split; first exact hAction.
by rewrite scalerN scaleNr opprK.
Qed.
