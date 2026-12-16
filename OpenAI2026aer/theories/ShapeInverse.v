(** OpenAI (2026), Lemmas 2.2–2.3, blueprint lt:new-shape.
    Inverting the identity minus the shape operator. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerProductLaws Bilinear Hom HomInner
  MetricSubsetBackground InnerMetric HilbertFormCompactness HomNormBound InnerNorm InnerCauchy OrthonormalFamilies.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From Federer Require Import TensorUP HomSpaceTopology TraceDefinition TraceCyclic
  AdjointUP Adjoint HomInnerCoordinates HomInnerTrace EuclideanHomOperator.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum.
From Federer Require Import LinearBasis FiniteSpans OrthonormalCapacityExtension
  OrthogonalInjectionSpaces BasisEigenvalueDeterminant EuclideanLinearMaps ExteriorDeterminant.

From Federer Require Import EuclideanSmallLinearInverse HomOperatorNorm
  InnerNormInequalities.
From MK2 Require Import HeightShapeEigenbasis.
From OpenAI2026aer Require Import TiltDeterminant JacobianProducts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShapeInverse.
Variables (R : realType) (n m : nat).
Local Notation V := (R_n R n).
Local Notation G := (projection_grassmann R n m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R n).
Local Notation N := (inner_norm hB).
Local Notation P T := (set_val (T : G) : Hom V V).
Local Notation H := (Hom V V).
Local Notation IP := (hom_inner hB hB basis).
Local Notation hIP := (hom_inner_productP hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation Id := (hom_of_linear (linear_id V)).
Local Notation perp T := (Id - P T).
Local Notation detL F := (@euclidean_det R n (hom_as_linear F)).
Local Notation ON := (@euclidean_operator_norm R n n).
Variable S : G.
Local Notation hs := (projection_grassmannP S).
Variable A : H.
Hypotheses (horizontal : forall x, P S (A x) = A x)
  (fixed : forall x, A (P S x) = A x)
  (sym : forall x y, B (A x) y = B x (A y))
  (small : 2 * ON A <= 1).

(** Source for [aer_shape_determinant]: blueprint lt:new-shape,
    eq:lt:sh:det. Use the same eigenframe to compute the determinant
    and the trace. *)
Theorem aer_shape_determinant :
  (m <= n)%N ->
  (2^+m)^-1 <= detL (Id-A) <= 2^+m /\
  `|detL (Id-A) - 1 + tr A| <= 2^+m * (ON A)^+2.
Proof.
move=> mn.
have [u [a [orth [frame eig]]]] := @mk2_height_shape_tangent_eigenbasis R n m
  (P S) A hs horizontal sym.
have bounds i : `|a i| <= ON A.
  have unit : N (u i) = 1 by apply: inner_norm_value; rewrite ?ler01 // orth eqxx expr1n.
  have h := hom_operator_norm_bound hB hB basis A (u i).
  by rewrite eig inner_normZ unit !mulr1 in h.
have trace : tr A = \sum_i a i.
  rewrite (aer_horizontal_trace fixed frame).
  by apply: eq_bigr=> i _; rewrite eig (inner_scalel hB) orth eqxx /= mulr1.
rewrite (aer_horizontal_determinant mn orth frame fixed eig) trace.
have a0 : 0 <= ON A by exact: hom_operator_norm_nonnegative.
by have [low _ rest] := aer_shape_product a0 small bounds.
Qed.

(** Source for [aer_shape_inverse]: blueprint lt:new-shape,
    eq:lt:sh:structure. Obtain the inverse from the strict norm
    inequality in Federer (1969), 3.1.23, p. 237. *)
Lemma aer_shape_inverse : exists L : H, cancel (Id-A) L /\ cancel L (Id-A).
Proof.
have diff x : N ((Id-A) x - x) <= ON A * N x.
  rewrite (linB (hom_eval_linear _)) hom_of_linearE.
  change (N (x - A x - x) <= ON A * N x).
  by rewrite addrAC subrr add0r inner_normN; exact: hom_operator_norm_bound.
have lt : ON A < 1 by have sm := small; lra.
have [L [_ inv]] := euclidean_small_linear_inverse lt diff.
by exists L.
Qed.

Variable L : H.
Hypotheses (inv : cancel (Id-A) L) (inv' : cancel L (Id-A)).

(** Source for [aer_shape_inverse_structure]: blueprint lt:new-shape,
    eq:lt:sh:structure. The inverse is symmetric, commutes with the
    tangent projection and fixes the normal space. *)
Theorem aer_shape_inverse_structure :
  [ /\ forall x y, B (L x) y = B x (L y),
    forall x, L (P S x) = P S (L x) &
    forall x, P S x = 0 -> L x = x ].
Proof.
have E x : (Id-A) x = x-A x by rewrite (linB (hom_eval_linear _)) hom_of_linearE.
have sy x y : B ((Id-A) x) y = B x ((Id-A) y).
  by rewrite !E (bilBl hb) (bilBr hb) sym.
split.
- by move=> x y; rewrite -[in RHS](inv' x) sy inv'.
- move=> x; apply: (can_inj inv); rewrite inv'.
  by rewrite -[in LHS](inv' x) !E (linB (hom_linear (P S))) horizontal fixed.
move=> x zero.
have eqn : (Id-A) x = x by rewrite E -(fixed x) zero (lin0 (hom_linear A)) subr0.
by rewrite -[in LHS]eqn inv.
Qed.
(** Source for [aer_shape_inverse_norms]: blueprint lt:new-shape,
    eq:lt:sh:norms. Estimate the inverse at x by applying the
    triangle inequality to x and A(L(x)). *)
Theorem aer_shape_inverse_norms :
  [ /\ ON (Id-A) <= 3/2, ON L <= 2 & ON (L-Id) <= 2 * ON A ].
Proof.
have sm := small.
have a0 : 0 <= ON A by exact: hom_operator_norm_nonnegative.
have E x : (Id-A) x = x-A x by rewrite (linB (hom_eval_linear _)) hom_of_linearE.
have bound x : N (A x) <= ON A * N x by exact: hom_operator_norm_bound.
have vec x : N (L x) <= 2 * N x.
  have ex : x + A (L x) = L x by rewrite -[in X in X + _ = _](inv' x) E subrK.
  have tri := inner_norm_triangle hB x (A (L x)); rewrite ex in tri.
  have h := bound (L x); have n0 := inner_norm_nonnegative hB (L x).
  by nra.
split.
- apply: (@hom_operator_norm_least R V V B B hB hB n _ basis).
    by lra.
  move=> x; rewrite E; apply: (le_trans (inner_norm_triangle hB _ _)).
  rewrite inner_normN; have h := bound x; have x0 := inner_norm_nonnegative hB x.
  by nra.
- exact: (@hom_operator_norm_least R V V B B hB hB n _ basis _ _ (ler0n _ _) vec).
apply: (@hom_operator_norm_least R V V B B hB hB n _ basis).
  exact: mulr_ge0 (ler0n _ _) a0.
move=> x.
have diff : (L-Id) x = A (L x).
  rewrite (linB (hom_eval_linear _)) hom_of_linearE.
  change (L x - x = A (L x)).
  by rewrite -[in X in _ - X = _](inv' x) E subKr.
rewrite diff; apply: (le_trans (bound _)).
by rewrite [2 * ON A]mulrC -mulrA ler_wpM2l //; exact: vec.
Qed.
End ShapeInverse.
