(** MK2, Lemma 6.11, p. 19. Apply continuity to a path of
    bounded linear maps from the Sobolev domain to the load space.
    The initial Laplace isomorphism identifies the two spaces. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import Hom HomCompositionDeterminant RealNormUP NormMetric
  NormMetricScaleContinuity RealMetricBackground CompleteMetricUP AlgebraUP
  AlgebraInverseUP NormDifferentialUP NormOperatorNormUP ContinuousOperatorUP
  ContinuousOperatorAlgebraUP ContinuousOperatorAlgebraLaws ContinuousOperatorAlgebraSealed.
From MK2 Require Import DirichletContinuity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletBanachPath.
Variables (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R).
Hypothesis hNX : is_real_norm NX.
Hypothesis hComplete : is_complete_metric_space (real_norm_metric_space hNX).
Variables (L P : Hom X Y) (J : Hom Y X).
Local Notation S t := (L+t*:P).

Theorem mk2_6_11_bounded_linear_dirichlet_path (I : set (real_line_metric R))
    (C B : R) :
  closed I -> connected I -> I 0 -> 0 <= C -> 0 <= B ->
  cancel L J -> cancel J L ->
  norm_bounded_linear NX NY P -> norm_bounded_linear NY NX J ->
  (forall z, NY (L z) <= B*NX z) ->
  (forall t z, I t -> NX z <= C*NY (S t z)) ->
  forall t, I t -> exists V : Hom Y X, cancel V (S t) /\ cancel (S t) V /\
    forall f, NX (V f) <= C*NY f.
Proof.
move=> hClosed hConn hI0 hC hB hLJ hJL [d [hd hP]] [e [he hJ]] hBound hUniform.
pose A := @ContinuousOperatorAlgebra.space R X NX hNX.
pose eval := @ContinuousOperatorAlgebra.evaluation R X NX hNX.
pose N := @ContinuousOperatorAlgebra.norm R X NX hNX.
have hA := @ContinuousOperatorAlgebra.laws R X NX hNX.
have hOp := operator_algebra_space hA.
have hN := operator_algebra_norm_is_norm hNX hA.
have hMul := operator_algebra_norm_product hA.
have hComp := @operator_algebra_complete R X NX hNX A eval N hA hComplete.
have hJP : norm_bounded_linear NX NX (hom_comp J P).
  exists (e*d); split; first exact: mulr_ge0 he hd.
  move=> z; rewrite hom_compE -mulrA.
  exact: le_trans (hJ (P z)) (ler_wpM2l he (hP z)).
have [a ha] := continuous_operator_surjective hOp hJP.
pose Q (t : real_line_metric R) : real_norm_metric_space hN := alg_one A+t*:a.
have hEval t z : L (eval (Q t) z) = S t z.
  rewrite /Q linearD linearZ /= (operator_algebra_identity hA) ha hom_of_linearE /=.
  rewrite linearD linearZ /= hJL.
  by rewrite /=.
have hQL t x y : alg_mul A (Q t) x = y -> forall z, eval (Q t) (eval x z)=eval y z.
  move=> h z.
  by rewrite -hom_compE -(operator_algebra_composition hA) h.
have hQR t x y : alg_mul A x (Q t) = y -> forall z, eval x (eval (Q t) z)=eval y z.
  move=> h z.
  by rewrite -hom_compE -(operator_algebra_composition hA) h.
have hId z : eval (alg_one A) z=z.
  by rewrite (operator_algebra_identity hA) hom_of_linearE.
have hQ : continuous Q.
  apply: (@metric_fixed_lipschitz_continuous R _ _ Q (N a) (real_seminorm_nonnegative hN.1 a)).
  move=> s t; change (N (Q s-Q t) <= N a*`|s-t|).
  have eQ : Q s-Q t=(s-t)*:a.
    by rewrite /Q opprD addrACA subrr add0r scalerBl.
  have eN : N ((s-t)*:a)=`|s-t|*N a := real_seminorm_scale hN.1 (s-t) a.
  by rewrite eQ eN mulrC.
have hInit : exists T, is_two_sided_algebra_inverse (Q 0) T.
  exists (alg_one A); by rewrite /Q scale0r addr0; split; rewrite alg_unitl.
have hInvN t T : I t -> is_two_sided_algebra_inverse (Q t) T -> N T <= C*B.
  move=> ht hT.
  apply: (norm_operator_least (continuous_operator_norm_laws hOp T) (mulr_ge0 hC hB))=> z.
  have hf : S t (eval T z)=L z by rewrite -hEval (@hQL t T _ hT.1) hId.
  rewrite -mulrA.
  apply: le_trans (hUniform t (eval T z) ht) _.
  by rewrite hf; exact: (@ler_wpM2l R C hC _ _ (hBound z)).
move=> t ht.
have [T hT] := @mk2_6_11_continuation R (real_line_metric R) A N hN hMul hComp
  Q I 0 (C*B) hQ hClosed hConn hI0 hInit (mulr_ge0 hC hB) hInvN t ht.
exists (hom_comp (eval T) J).
have hRight f : S t (eval T (J f))=f.
  by rewrite -hEval (@hQL t T _ hT.1) hId hJL.
split; first by move=> f; rewrite hom_compE hRight.
split.
- move=> z; rewrite hom_compE -hEval hLJ.
  by rewrite (@hQR t T _ hT.2) hId.
move=> f; rewrite hom_compE.
by move: (hUniform t (eval T (J f)) ht); rewrite hRight.
Qed.
End DirichletBanachPath.
