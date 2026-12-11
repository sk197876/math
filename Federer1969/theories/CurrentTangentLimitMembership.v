(** Federer (1969), 4.3.16, pp. 455–456. A local flat limit of
    locally flat currents belongs to the same original local flat
    class, as used for the tangent limit in 4.3.17(1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CoveringFamilyUP MetricClosedBalls
  EuclideanNormClosedBalls
  CurrentSpaces CurrentBoundary CurrentSupportGeometry CurrentSupportLinearUnion
  FlatCurrentsUP FlatCurrentUnion LocallyFlatPointCriterion
  CurrentLocallyFlatBoundary IntegralCurrentClassesUP
  IntegralCurrentLocalClasses
  IntegralCurrentUnionInclusions ModuleQuotient
  CurrentTangentLocalFlat CurrentTangentRescaling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentLimitMembership.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n setT hFull m).
Local Notation Flat := (@is_flat_current R h2 n m setT hFull).
Local Notation LFlat := (@is_locally_flat_current R h2 n m setT hFull).
Local Notation spt := (@current_support R h2 n setT hFull m).
Local Notation bd := (@current_boundary R h2 n m setT hFull).
Local Notation Limit := (@is_current_local_flat_limit_at_infinity R h2 n m).

(** Source for [current_local_flat_limit_locally_flat]: the local
    flat convergence of 4.3.16, pp. 455–456, makes the limit agree
    near each point with a flat current obtained from one local
    model of an approximant and its residual and filling. *)
Lemma current_local_flat_limit_locally_flat
    (F : forall r : R, 0 < r -> C) (P : C) :
  (forall r hr, LFlat (F r hr)) -> Limit F P -> LFlat P.
Proof.
move=> hF hL.
apply: (@locally_flat_point_criterion R h2 n m setT hFull P).2.
move=> x _.
pose W := @metric_open_ball R XT x 1.
pose K := @metric_closed_ball R XT x 1.
have hW : @open XT W := @metric_open_ball_open R XT x 1.
have hxW : W x by rewrite /W /metric_open_ball /= mdistxx ltr01.
have hK : @compact XT (closure W).
  apply: (@subclosed_compact XT (closure W) K (@closed_closure XT W)
    (@euclidean_norm_closed_ball_compact R n x 1)).
  rewrite [X in _ `<=` X]((closure_id _).1
    (@metric_closed_ball_closed R XT x 1)).
  apply: closureS=> y hy; exact: ltW hy.
have [r [hr hR]] := hL W hW hK 1 ltr01.
pose S := F r hr.
have [A [B [hA [hB [_ hNear]]]]] := hR r hr (lexx r).
have [Q [hQ hQNear]] := (@locally_flat_point_criterion R h2 n m setT hFull S).1
  (hF r hr) x Logic.I.
have hFlatA : Flat A := (rectifiable_current_is_flat_finite_mass hA).1.
have hFlatB := (rectifiable_current_is_flat_finite_mass hB).1.
have hFlatD := @flat_current_boundary R h2 n m setT hFull B hFlatB.
pose Aflat := @flat_current_union_subspace R h2 n m setT hFull.
exists (Q - A - bd B); split.
- exact: (@subspace_sub R C Aflat (Q - A) (bd B)
    (@subspace_sub R C Aflat Q A hQ hFlatA) hFlatD).
have e : P - (Q - A - bd B) = (-1) *: (S - P - A - bd B) + (S - Q).
  rewrite scaleN1r [RHS]addrC !opprD !opprK !addrA.
  by rewrite [S - Q - S]addrAC subrr add0r [-Q + P]addrC.
rewrite e => hAt.
have hUnion := @current_support_linear_union R h2 n m setT hFull (-1)
  (S - P - A - bd B) (S - Q) x hAt.
case: hUnion=> hX; last exact: hQNear hX.
exact: (@hNear x hX hxW).
Qed.

(** Source for [current_tangent_rescale_limit_locally_flat]: the
    actual tangent limit of a locally rectifiable current lies in
    F_m^loc in the convergence statement of 4.3.17(1), p. 457. *)
Lemma current_tangent_rescale_limit_locally_flat (T P : C) b :
  @is_locally_rectifiable_current R h2 n setT hFull m T ->
  Limit (fun r hr => @current_tangent_rescale R h2 n m b r hr T) P -> LFlat P.
Proof.
move=> hTR hL; apply: current_local_flat_limit_locally_flat hL => r hr.
apply: locally_integral_flat_current_is_locally_flat.
apply: locally_rectifiable_current_is_integral_flat.
exact: (@current_tangent_rescale_locally_rectifiable R h2 n m b r hr T hTR).
Qed.
End CurrentTangentLimitMembership.
