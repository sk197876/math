(** OpenAI (2026), Lemma 2.3(1)–(2), blueprint lt:jacobian.
    Pointwise estimates at a point of the tube. *)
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

From Federer Require Import EuclideanLinearJacobian.
From OpenAI2026aer Require Import PlaneJacobian ShapeInverse JacobianRatio.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section JacobianBounds.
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
Hypothesis mn : (m <= n)%N.
Variable L : H.
Hypothesis inv : cancel (Id-A) L.
Variable T : G.
Local Notation F := (aer_tilt_operator S T).
Local Notation e := (aer_tilt S T).
Local Notation f := (tr (hom_comp F F)).
Local Notation J := (euclidean_linear_jacobian m (hom_comp (hom_comp L (P S)) (P T))).
Local Notation K := ((2:R)^+m).

(** Source for [aer_jacobian_bounds]: blueprint lt:jacobian,
    item:lt:jac:formula and item:lt:jac:signed. Here X and h
    denote the norms of the second fundamental form and mean
    curvature and z denotes distance to the centre. *)
Theorem aer_jacobian_bounds (h z X : R) :
  `|tr A| <= h*z -> ON A <= X*z ->
  [ /\ J = Num.sqrt (detL (Id-F)) / detL (Id-A),
    0 <= J <= K,
    `|J-1| <= K * (e + (h*z + K*(X^+2*z^+2))) &
    2*(1-J)-e <= f + 2*K*(h*z + K*(X^+2*z^+2)) ].
Proof.
move=> mean curvature.
have K0 : 0 < K by rewrite exprn_gt0 // ltr0n.
have [/andP [lower _] rest] := @aer_shape_determinant R n m S A horizontal fixed sym small mn.
have d0 : 0 < detL (Id-A) by apply: lt_le_trans lower; rewrite invr_gt0.
have formula := @aer_nearest_jacobian R n m S mn A horizontal fixed sym L T inv d0.
have delta : `|detL (Id-A) - 1| <= h*z + K*(X^+2*z^+2).
  rewrite -[detL (Id-A)-1](addrK (tr A)) addrC.
  apply: (le_trans (ler_normD _ _)).
  rewrite normrN; apply: lerD mean _.
  apply: le_trans rest _; rewrite ler_wpM2l ?(ltW K0) // -exprMn.
  have a0 : 0 <= ON A by exact: hom_operator_norm_nonnegative.
  by rewrite (ler_sqr a0 (le_trans a0 curvature)).
have [b [bounds sum square det]] := aer_tilt_determinant mn S T.
have [/andP [p0 p1] diff tilt signed] := aer_tilt_product bounds.
have rt : 0 <= Num.sqrt (detL (Id-F)) <= 1.
  rewrite det; apply/andP; split; first exact: sqrtr_ge0.
  by rewrite -[X in _ <= X]sqrtr1 ler_wsqrtr.
have one : 1-Num.sqrt (detL (Id-F)) <= e by rewrite det sum; exact: le_trans diff tilt.
rewrite -det -sum -square in signed.
have [r u v] := aer_jacobian_ratio K0 lower rt one signed delta.
by rewrite formula; split.
Qed.
(** Source for [aer_jacobian_uniform]: blueprint lt:jacobian,
    item:lt:jac:formula and item:lt:jac:signed. Use the same
    weight l as in st:curved and take it to be zero in st:flat. *)
Theorem aer_jacobian_uniform (h z X k l : R) :
  `|tr A| <= h*z -> ON A <= X*z ->
  0 <= X <= k -> 0 <= l -> 2*h*z <= l -> X^+2*z^+2 <= k^+2 * l ->
  [ /\ 0 <= J <= K, `|J-1| <= K*(1+K*k^+2)*(e+l) &
    2*(1-J)-e <= e^+2 + (K+2*K^+2*k^+2)*(z^+2+h^+2) ].
Proof.
move=> mean curvature Xk l0 hz Xz.
have K0 : 0 <= K by rewrite exprn_ge0 // ler0n.
have [/andP [e0 _] sq] := aer_tilt_trace_square S T.
rewrite le_min in sq; move: sq=> /andP [_ sq].
have [_ range abs signed] := @aer_jacobian_bounds h z X mean curvature.
have [first second] := aer_jacobian_uniform_errors K0 e0 sq Xk l0 hz Xz.
split=> //; [exact: le_trans abs first | exact: le_trans signed second].
Qed.
End JacobianBounds.
