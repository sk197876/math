(** Federer (1969), 5.4.11, p. 633. Differentiate the
    orthogonality identity to obtain a skew-adjoint operator. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import Hom AlgebraUP RealNormUP NormDifferentialUP NormBoundedBilinearUP
  NormSourceChart NormBilinearDifferentialAlgebra NormDifferentialBilinearProduct
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  EuclideanHomOperator EuclideanAdjoint EuclideanInnerProduct InnerProductUP InnerProductLaws AdjointLaws
  ContinuousOperatorAlgebraLaws.
From Federer Require Import EuclideanEndomorphismAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OrthogonalFrameDerivative.
Variables (R : realType) (n : nat).
Local Notation A := (@euclidean_endomorphism_algebra R n).
Local Notation N := (@euclidean_operator_norm R n n).
Local Notation hN := (@euclidean_operator_norm_is_norm R n n).
Local Notation adj := (@euclidean_endomorphism_adjoint R n).
Local Notation mul := (alg_mul A).
Local Notation one := (alg_one A).

(** Source for [euclidean_endomorphism_adjoint_bounded]:
    5.4.11, p. 633. Differentiating the orthogonality identity. This
    supporting lemma gives bounded linearity of the adjoint. *)
Lemma euclidean_endomorphism_adjoint_bounded : norm_bounded_linear N N adj.
Proof.
exists 1; split; first exact ler01.
by move=> f; rewrite mul1r; exact: euclidean_endomorphism_adjoint_bound.
Qed.

(** Source for [euclidean_endomorphism_multiplication_bounded]:
    5.4.11, p. 633. Differentiating the orthogonality identity. This
    supporting lemma gives bounded bilinearity of composition. *)
Lemma euclidean_endomorphism_multiplication_bounded : norm_bounded_bilinear N N N mul.
Proof.
split; first exact (alg_bilinear A).
exists 1; split; first exact ler01.
by move=> f g; rewrite mul1r; exact: euclidean_endomorphism_norm_product.
Qed.

(** Source for [differential_of_orthogonal_frame_skew]:
    5.4.11, p. 633. The skew-adjointness of the normalized differential
    before the correction. Direct formalisation by differentiating the
    orthogonality identity and using uniqueness of the differential. *)
Lemma differential_of_orthogonal_frame_skew (X : lmodType R) (NX : X -> R)
    (hNX : is_real_norm NX) (U : set X) (g : X -> A) (a : X) (L : Hom X A) :
  (forall x,U x -> mul (adj (g x)) (g x) = one) ->
  has_norm_differential NX N U g a L ->
  forall v, adj (mul (adj (g a)) (L v)) = -mul (adj (g a)) (L v).
Proof.
move=> hOrth hL v.
have hAd := @norm_differential_linear_postcompose R X A A NX N N hNX hN hN U g a L adj
  hL euclidean_endomorphism_adjoint_bounded.
have hM x y : N (mul x y) <= 1 * (N x*N y).
  by rewrite mul1r; exact: euclidean_endomorphism_norm_product.
have hP := @norm_differential_bilinear_product R X A A A NX N N N hNX hN hN hN
  mul (alg_bilinear A) 1 U (fun x => adj (g x)) g a (hom_comp adj L) L ler01 hM hAd hL.
have hConst := @norm_differential_constant R X A NX N hNX hN U a one (norm_differential_interior hL).
have hZ := @norm_differential_domain_agreement R X A NX N hNX U
  (fun _ => one) (fun x => mul (adj (g x)) (g x)) a 0 (fun x hx=>esym (hOrth x hx)) hConst.
have hEq := norm_differential_unique hNX hN hP hZ.
have hAt := congr1 (fun F : Hom X A => F v) hEq.
change (mul (adj (L v)) (g a)+mul (adj (g a)) (L v) = 0) in hAt.
have hAdj2 z : adj (adj z)=z.
  apply: hom_ext=> y; apply: (@inner_vectors_ext R _ _ (@euclidean_inner_productP R n))=> x.
  change (euclidean_inner_product x (euclidean_adjoint (euclidean_adjoint z) y)
    = euclidean_inner_product x (z y)).
  rewrite euclidean_adjoint_pairing.
  by rewrite (inner_symmetric (@euclidean_inner_productP R n) (euclidean_adjoint z x) y)
    euclidean_adjoint_pairing (inner_symmetric (@euclidean_inner_productP R n) (z y) x).
rewrite euclidean_endomorphism_adjoint_product hAdj2.
by move: (congr1 (fun y : A => y-mul (adj (g a)) (L v)) hAt); rewrite addrK sub0r.
Qed.
End OrthogonalFrameDerivative.
