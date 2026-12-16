(** Isakov (1987), Lemma 1, p. 284 of the English translation.
    Choose exactly as many points of the open lens as there
    are coefficients, so that their evaluation rows form a
    basis. The separation hypothesis is the polynomial
    identity property on the lens. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerProductUP FiniteIndependence FiniteSubsetSpan FiniteSpans FiniteSpanTransfer
  LinearBasis BasisSizeTransport FiniteBasisCriterion FiniteBasisComparison GramSchmidt OrthonormalisationUP
  InnerOrthogonality OrthonormalProjection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PointEvaluationBasis.
Variables (R : realType) (X : choiceType) (d : nat).
Local Notation C := (R_n R d).
Local Notation dot := (@euclidean_inner_product R d).
Local Notation hdot := (@euclidean_inner_productP R d).
Variables (U : set X) (row : X -> C).

Theorem isakov_lemma_1_point_evaluation_basis :
  (forall c, (forall x, U x -> dot c (row x) = 0) -> c = 0) ->
  exists points : 'I_d -> X,
    (forall j, U (points j)) /\ is_basis (fun j => row (points j)).
Proof.
move=> separates.
have [m [e [_ [independent [rows span]]]]] :=
  @finite_subset_independent_span R C d (@coordinate_basis R d) (@coordinate_basisP R d) (row @` U).
have [v orthonormalisation] := @gram_schmidt_exists R C dot hdot m e independent.
have orthonormal := orthonormalisation_orthonormal orthonormalisation.
have same_span := orthonormalisation_span orthonormalisation.
pose projection := @orthonormal_projection R C dot hdot 'I_m v.
have all_span c : in_finite_span e c.
  have orthogonal x : U x -> dot (c-projection c) (row x) = 0.
    move=> Ux.
    apply: (@inner_orthogonal_span R C dot hdot m v (c-projection c) (row x)).
    - exact: (@orthonormal_residual_orthogonal R C dot hdot 'I_m v orthonormal c).
    - apply: (same_span _).1; apply: span.
      by exists x.
  have eq := separates _ orthogonal.
  have same : c = projection c by apply/eqP; rewrite -subr_eq0 eq.
  rewrite {1}same.
  exact: (same_span _).2 (@orthonormal_projection_in_span R C dot hdot m v c).
have basis_e := finite_basis_criterion independent all_span.
have size : m = d := finite_basis_size basis_e (@coordinate_basisP R d).
have witnesses j : exists x, U x /\ row x = e j.
  have [x Ux equal] := rows j.
  by exists x.
have [points at_points] := choice witnesses.
exists (fun j => points (cast_ord (esym size) j)); split.
- by move=> j; exact: (at_points _).1.
have basis_cast := @basis_cast_size R C m d size e basis_e.
apply: (basis_congr _ basis_cast)=> j.
exact: (esym (at_points (cast_ord (esym size) j)).2).
Qed.

End PointEvaluationBasis.
