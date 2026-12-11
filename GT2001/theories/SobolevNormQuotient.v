(** Gilbarg and Trudinger (2001), §7.5, pp. 153–154.
    Pass from the seminorm of Sobolev representatives to the norm
    on their classes. Use Federer's linear quotient for the null
    subspace and retain componentwise limits of representatives. *)
From mathcomp Require Import all_boot all_order all_algebra generic_quotient
  boolp functions classical_sets reals topology.
From Federer Require Import ModuleQuotient RealNormUP RealSeminormDifference NormMetric
  CompleteMetricUP MetricSequentialCompleteness.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope quotient_scope.

Section SobolevNormQuotient.
Variables (R : realType) (V : lmodType R) (N : V -> R).
Hypothesis hN : is_real_seminorm N.

Definition gt_7_5_seminorm_kernel : @subspace R V.
Proof.
refine (@Subspace R V (fun x => N x=0) (real_seminorm_zero hN) _ _).
- move=> x y hx hy.
  apply/eqP; rewrite eq_le (real_seminorm_nonnegative hN) andbT.
  by move: (real_seminorm_triangle hN x y); rewrite hx hy addr0.
by move=> c x hx; rewrite (real_seminorm_scale hN) hx mulr0.
Defined.

Local Notation Q := (@module_quotient R V gt_7_5_seminorm_kernel).
Local Notation proj := (@quotient_projection R V gt_7_5_seminorm_kernel).

Definition gt_7_5_quotient_norm (z : Q) : R := N (repr z).

Lemma gt_7_5_quotient_norm_projection x : gt_7_5_quotient_norm (proj x)=N x.
Proof.
have hEq := @quotient_projection_surjective R V gt_7_5_seminorm_kernel (proj x).
have hNull := (@quotient_projection_eq R V gt_7_5_seminorm_kernel _ _).1 hEq.
change (N (repr (proj x)-x)=0) in hNull.
have h := real_seminorm_absolute_difference hN (repr (proj x)) x.
rewrite hNull normr_le0 in h.
exact: subr0_eq (eqP h).
Qed.

Theorem gt_7_5_quotient_norm_is_norm : is_real_norm gt_7_5_quotient_norm.
Proof.
split.
- constructor.
  + move=> x; exact: (real_seminorm_nonnegative hN (repr x)).
  + move=> c x.
    have e : c *: x = proj (c *: repr x) by rewrite linearZ /= quotient_projection_surjective.
    rewrite e gt_7_5_quotient_norm_projection.
    exact: (real_seminorm_scale hN c (repr x)).
  + move=> x y.
    have e : x+y=proj (repr x+repr y) by rewrite linearD /= !quotient_projection_surjective.
    rewrite e gt_7_5_quotient_norm_projection.
    exact: (real_seminorm_triangle hN (repr x) (repr y)).
move=> x hx.
have hEq : proj (repr x)=proj 0.
  apply/quotient_projection_eq.
  by change (N (repr x-0)=0); rewrite subr0.
by move: hEq; rewrite quotient_projection_surjective linear0.
Qed.

(** The representatives may converge only in the Sobolev seminorm.
    The metric on their classes is definite. *)
Theorem gt_7_5_quotient_norm_complete :
  (forall v : nat -> V,
    (forall eps : R, 0 < eps -> exists j, forall i k,
      (j <= i)%N -> (j <= k)%N -> N (v i-v k) < eps) ->
    exists w : V, forall eps : R, 0 < eps -> exists j, forall i,
      (j <= i)%N -> N (v i-w) < eps) ->
  is_complete_metric_space (real_norm_metric_space gt_7_5_quotient_norm_is_norm).
Proof.
move=> hComplete; apply: metric_sequentially_complete_is_complete=> u hCauchy.
pose v j : V := repr (u j).
have hV j : proj (v j) = u j := quotient_projection_surjective (u j).
have hDistance j k : mdist (u j) (u k) = N (v j-v k).
  change (gt_7_5_quotient_norm (u j-u k)=N (v j-v k)).
  by rewrite -(hV j) -(hV k) -linearB /= gt_7_5_quotient_norm_projection.
have hC : forall eps : R, 0 < eps -> exists j, forall i k,
    (j <= i)%N -> (j <= k)%N -> N (v i-v k) < eps.
  move=> eps he; have [j hj] := hCauchy eps he.
  exists j=> i k hi hk; by rewrite -hDistance; exact: hj.
have [w hw] := hComplete v hC.
exists (proj w)=> eps he.
have [j hj] := hw eps he; exists j=> i hi.
change (gt_7_5_quotient_norm (proj w-u i)<eps).
rewrite -hV -linearB /= gt_7_5_quotient_norm_projection (real_seminorm_subtract hN).
exact: hj i hi.
Qed.
End SobolevNormQuotient.
