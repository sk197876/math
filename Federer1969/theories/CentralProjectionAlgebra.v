(** Federer (1969), 4.2.4, printed p. 401: linear algebra supporting the
    projection with centre V. A member of G(X,q) is the span of an
    independent q termed family (1.6.2, p. 24), and an independent q
    termed family spans a member of G(X,q). Adjoining a vector outside
    the span gives a q+1 termed independent family. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals.
From Federer Require Import Hom ModuleQuotient SubspaceCarrier LinearBasis
  FiniteSpans FiniteSpanSpace FiniteIndependence FiniteBasisCriterion
  InfiniteSequence InvariantFiniteSpan GrassmannSubspaces FreeVector.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CentralAlgebra.
Variable R : realType.
Variable X : lmodType R.

(** Source for [central_basis_independent]: a basis is independent,
    Federer 1.1.2, p. 10, supporting 4.2.4, p. 401. *)
Lemma central_basis_independent (U : lmodType R) (I : finType) (e : I -> U) :
  is_basis e -> finite_independent e.
Proof.
move=> hb t ht i.
have h0 : basis_synthesis e (finite_coeff_vector t) = basis_synthesis e 0.
  by rewrite basis_synthesis_finite ht linear0.
have h1 := basis_synthesis_injective hb h0.
rewrite -(finite_coeff_vectorE t i) h1.
exact: free_zeroE.
Qed.

(** Source for [central_grassmann_family]: a member of G(X,q) is the span
    of an independent q termed family, Federer 1.6.2, p. 24, supporting
    4.2.4, p. 401. *)
Lemma central_grassmann_family q (P : G X q) :
  exists e : 'I_q -> X, finite_independent e /\
    forall v, grassmann_val P v <-> in_finite_span e v.
Proof.
case: P=> S [b hb] /=.
exists (fun i => @subspace_inclusion R X S (b i)); split.
  apply: (@finite_independent_map R _ (subspace_space S) X
    (@subspace_inclusion R X S) b).
    exact: (@subspace_val_injective R X S).
  exact: central_basis_independent.
move=> v; split.
- move=> hv.
  pose w := @subspace_lift R X S v hv.
  have hw := basis_coordinatesK hb w.
  rewrite basis_synthesis_finiteE in hw.
  have := congr1 (@subspace_inclusion R X S) hw.
  rewrite linear_sum.
  under eq_bigr do rewrite linearZ.
  move=> h; eexists; rewrite -[LHS](subspace_liftE hv); symmetry.
  exact: h.
- move=> hv; apply: (finite_span_subspace_contained _ hv)=> i.
  exact: subspace_valP.
Qed.

(** Source for [central_grassmann_of_family]: an independent q termed
    family spans a member of G(X,q), Federer 1.6.2, p. 24, supporting
    4.2.4, p. 401. *)
Lemma central_grassmann_of_family q (e : 'I_q -> X) :
  finite_independent e ->
  exists Z : G X q, forall v, grassmann_val Z v <-> in_finite_span e v.
Proof.
move=> he.
by exists (@GrassmannSubspace R X q (finite_span_subspace e)
  (ex_intro _ _ (finite_span_basisP he))).
Qed.

(** Source for [central_snoc_sum]: splitting off the last term of a
    combination of an adjoined family, supporting 4.2.4, p. 401. *)
Lemma central_snoc_sum q (e : 'I_q -> X) (v : X) (t : 'I_q.+1 -> R) :
  \sum_i t i *: ordinal_snoc e v i =
  \sum_j t (widen_ord (leqnSn q) j) *: e j + t ord_max *: v.
Proof.
rewrite big_ord_recr ordinal_snoc_last; congr (_ + _).
by apply: eq_bigr=> j _; rewrite ordinal_snoc_before.
Qed.

(** Source for [central_snoc_independent]: adjoining a vector outside the
    span of an independent family keeps it independent, Federer 1.6.1,
    p. 23, supporting 4.2.4, p. 401. *)
Lemma central_snoc_independent q (e : 'I_q -> X) (v : X) :
  finite_independent e -> ~ in_finite_span e v ->
  finite_independent (ordinal_snoc e v).
Proof.
move=> he hv; apply: finite_independent_snoc=> // t.
by apply/eqP=> h; apply: hv; exists t.
Qed.

End CentralAlgebra.
