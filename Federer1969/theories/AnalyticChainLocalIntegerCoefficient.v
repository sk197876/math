(** Federer (1969), 4.2.28, p. 434. The original signed
    integer constancy gives a coefficient on each isolated
    regular block. The comparison is on the original domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  AlternatingForms CurrentCoefficientNorms CurrentSpaces CurrentBoundary
  CurrentSupportGeometry CurrentSupportNegate FunctionalSupportRelativeClosed
  EuclideanSubmanifoldUP EuclideanSubmanifoldComponents FunctionalSupportUP
  IntegralCurrentClassesUP SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientedGermSupport
  FlatChainLocalisationSupplement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticLocalIntegerCoefficient.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := (j.+1).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VT :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation CT := (@current_space R h2 n W hW m).
Local Notation spt := (@current_support R h2 n W hW m).
Local Notation sptB T := (@current_support R h2 n W hW j
  (@current_boundary R h2 n j W hW T)).
Variables (B O : set X) (a : X).
Hypothesis hO : @open XT O.
Hypothesis hOW : O `<=` W.
Hypothesis hBO : B `<=` O.
Hypothesis hB : @is_euclidean_submanifold R n m 1%N B.
Local Notation C := (@connected_component XT B a).
Variable (zeta : set_type (C : set XT) -> VT).
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m C zeta.
Variables T P : CT.
Hypothesis hLocal : @is_locally_integral_flat_current R h2 n W hW m T.
Hypothesis hP : @is_submanifold_orientation_current R h2 n m W hW C zeta P.
Hypothesis hIsolated : (spt T `&` O) `<=` B.
Hypothesis hBoundary : sptB T `<=` (W `\` B).

(** Source for [analytic_chain_local_integer_coefficient]:
    the coefficient r of the original Federer 4.2.28,
    p. 434 regular block comparison is the signed integer
    of 4.2.27, taken to be zero if the block misses the support. *)
Theorem analytic_chain_local_integer_coefficient :
  exists k : int, spt (T - k%:~R *: P) `<=` (W `\` C).
Proof.
have hBW x (hx : B x) : W x := @hOW x (@hBO x hx).
have hCW x (hx : C x) : W x :=
  hBW x (@connected_component_sub XT B a x hx).
case: (pselect (exists x, C x /\ spt T x)) => hMeet.
- have [F [hF eF]] := @functional_support_relative_closed R X
    (A_m X R^o m) NX hNX W (@current_test_space R h2 n W hW m)
    (@current_test_value R h2 n W hW m) (@current_value R h2 n W hW m T).
  have eSpt : spt T = W `&` F := eF.
  have eExt : spt T `\` B = W `&` (F `&` ~` O).
    apply/seteqP; split=> x.
    + move=> [hx hnB].
      have hx' : (W `&` F) x by rewrite -eSpt.
      split; first exact hx'.1.
      split; first exact hx'.2.
      move=> hxO; apply: hnB; exact: (@hIsolated x (conj hx hxO)).
    move=> [hxW [hxF hnO]].
    split.
    + by rewrite eSpt; split.
    move=> hxB; exact: hnO (@hBO x hxB).
  have hExtraneous : @closed (subspace (W : set XT)) (spt T `\` B).
    apply/closed_subspaceP; exists (F `&` ~` O).
    + exact: closedI hF (open_closedC hO).
    rewrite eExt.
    apply/seteqP; split.
    + by move=> x [hx hWx]; split; [split |].
    by move=> x [[_ hx] hWx]; split.
  have [k [_ hGerm]] :=
    @federer_4_2_27_supplement R h2 n j W hW B hBW hB a T hLocal
      hExtraneous hBoundary hMeet zeta hZeta.
  exists k.
  have hCM := @euclidean_submanifold_component R n m 1%N B a hB.
  exact: (@submanifold_oriented_germ_support_iff R h2 n m W hW C
    hCW hCM zeta hZeta T P hP k%:~R).1 hGerm.
exists 0%Z; rewrite mulr0z scale0r subr0=> x hx.
split; first exact hx.1.
move=> hxC; apply: hMeet; by exists x.
Qed.
End AnalyticLocalIntegerCoefficient.
