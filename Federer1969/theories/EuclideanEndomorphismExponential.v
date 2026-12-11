(** Federer (1969), 5.4.11, p. 633. The exponential of an
    endomorphism, with its norm, adjoint, and orthogonality laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology sequences exp.
From Federer Require Import TensorUP Hom AlgebraUP EuclideanHomOperator RealNormUP
  NormMetric NormDifferentialUP NormRegularity ContinuousOperatorAlgebraLaws.
From Federer Require Import EuclideanEndomorphismAlgebra NormAlgebraExponentialSeries
  NormAlgebraExponentialAddition NormAlgebraExponentialTransport NormAlgebraExponentialBound
  NormAlgebraExponentialPolynomial NormAlgebraExponentialSmooth NormAlgebraExponentialDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EuclideanExponential.
Variables (R : realType) (n : nat).
Local Notation A := (@euclidean_endomorphism_algebra R n).
Local Notation N := (@euclidean_operator_norm R n n).
Local Notation hN := (@euclidean_operator_norm_is_norm R n n).
Local Notation T := (real_norm_metric_space hN).
Local Notation adj := (@euclidean_endomorphism_adjoint R n).
Local Notation mul := (alg_mul A).
Local Notation one := (alg_one A).
Local Notation S := (@norm_algebra_exponential_partial R A).

(** Source for [euclidean_endomorphism_exponential_exists]:
    5.4.11, p. 633. The opening exponential properties and its first
    derivative at zero used in the second paragraph. Direct formalisation
    for the operator norm on finite-dimensional Euclidean endomorphisms,
    including dimension zero. *)
Theorem euclidean_endomorphism_exponential_exists :
  exists E : A -> A,
    (forall x, (fun j => (S x j : T)) @ \oo --> (E x : T)) /\
    norm_class_all_orders hN hN setT E /\
    E 0 = one /\
    has_norm_differential N N setT E 0 (hom_of_linear (linear_id A)) /\
    (forall x, N (E x) <= expR (N x)) /\
    (forall x, adj (E x) = E (adj x)) /\
    (forall x (s t : R), E ((s+t) *: x) = mul (E (s *: x)) (E (t *: x))) /\
    (forall x, adj x = -x -> mul (adj (E x)) (E x) = one /\ mul (E x) (adj (E x)) = one) /\
    forall p x, mul p x=mul x p -> mul p (E x)=mul (E x) p.
Proof.
have hOp := @euclidean_endomorphism_algebra_operator R n.
have hM := @euclidean_endomorphism_norm_product R n.
have h1 := operator_algebra_norm_identity hOp.
have hC := @euclidean_endomorphism_algebra_complete R n.
have [E [hE hUniform]] := @norm_algebra_exponential_series_exists R A N hN hM hC.
have hAdjBound : norm_bounded_linear N N adj.
  exists 1; split; first exact ler01.
  move=> f; rewrite mul1r; exact: euclidean_endomorphism_adjoint_bound.
have hAdj := @norm_algebra_exponential_antimultiplicative R A N hN E hE adj hAdjBound
  (@euclidean_endomorphism_adjoint_identity R n) (@euclidean_endomorphism_adjoint_product R n).
have hAdd := @norm_algebra_exponential_scaled_add R A N hN hM E hE.
have hZero := @norm_algebra_exponential_zero R A N hN E hE.
have hAnalytic := @norm_algebra_exponential_analytic_at_zero R A N hN hM E hC (hUniform 1 ler01).
exists E; split; first exact hE.
split; first exact (@norm_algebra_exponential_smooth R A N hN hM E hE hAnalytic).
split; first exact hZero.
split; first exact (@norm_algebra_exponential_differential_at_zero R A N hN hM E hE).
split; first exact (@norm_algebra_exponential_bound R A N hN E hM h1 hUniform).
split; first exact hAdj.
split; first exact hAdd.
split.
- move=> x hx; rewrite hAdj hx.
  have heL := hAdd x (-1) 1.
  have heR := hAdd x 1 (-1).
  rewrite addNr scale0r scaleN1r scale1r hZero in heL.
  rewrite addrN scale0r scaleN1r scale1r hZero in heR.
  exact (conj (esym heL) (esym heR)).
move=> p x hpx.
exact (@norm_algebra_exponential_commutes R A N hN E hE p x hM hpx).
Qed.
End EuclideanExponential.
