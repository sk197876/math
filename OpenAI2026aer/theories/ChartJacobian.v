(** OpenAI (2026), Lemma 2.2, blueprint lt:new-divergence.
    The volume factor of a submanifold chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
From Federer Require Import EuclideanExteriorGramAnalytic EuclideanLinearJacobian
  TangentIsometryPartialJacobian EuclideanOrthonormalJacobian EuclideanLinearMaps ExteriorNorm
  TopMiddleJacobianComposition HomCompositionDeterminant OrthogonalMaps OrthonormalFrameMap
  NormAnalyticUP NormAnalyticLocal NormAnalyticOperations ScalarNormalizationRegularity
  NormDifferentialLine NormedCurveDerivativeUP RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives.
From Allard Require Import AllardJacobians.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartJacobian.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation G := (projection_grassmann R n m).
Local Notation P S := (set_val (S : G) : Hom V V).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation Id := (hom_of_linear (linear_id V)).

(** Source for [aer_jacobian_square_class]: blueprint lt:new-divergence,
    eq:lt:div:euclid. The square is the Gram polynomial on the
    images of an orthonormal basis, by Federer (1969), 1.7.5–6,
    pp. 32–34, and 3.2.33, p. 270. *)
Lemma aer_jacobian_square_class j :
  norm_class GO GA setT (fun L => (J L)^+2) j.
Proof.
have analytic := @euclidean_exterior_word_gram_analytic R m n m (@coordinate_basis R m).
have smooth := norm_analytic_class_all_orders analytic j.
apply: (norm_class_domain_agreement _ smooth)=> L _.
by rewrite (euclidean_jacobian_orthonormal_frame L (@coordinate_basis_orthonormal R m))
  exterior_norm_square.
Qed.

(** Source for [aer_jacobian_factor_class]: blueprint lt:new-divergence.
    The square root is taken on the open set where the differential
    is injective. *)
Theorem aer_jacobian_factor_class j :
  norm_class GO GA [set L : H | injective L] J j.
Proof.
have s := norm_class_composition (aer_jacobian_square_class j) (scalar_square_root_norm_class R j).
have eqn : [set L : H | injective L] = [set L : H | setT L /\ 0 < (J L)^+2].
  apply/seteqP; split=> L.
  - move=> inj; split=> //.
    exact: exprn_gt0 ((euclidean_linear_jacobian_top_positive L).2 inj).
  move=> [_ gt]; apply: (euclidean_linear_jacobian_top_positive L).1.
  case: (eqVneq (J L) 0)=> [zero|nz].
  - by rewrite zero expr0n /= ltxx in gt.
  by rewrite lt_def nz euclidean_linear_jacobian_nonnegative.
rewrite eqn; apply: (norm_class_domain_agreement _ s)=> L _.
by rewrite sqrtr_sqr ger0_norm ?euclidean_linear_jacobian_nonnegative.
Qed.
(** Source for [aer_chart_factor]: blueprint lt:new-divergence,
    eq:lt:div:euclid. Factor through an orthonormal frame of the
    tangent space, as in Allard (1972), 2.4, p. 422. *)
Lemma aer_chart_factor (S : G) (L : Hom V V) (M : H) :
  (forall x, P S (M x) = M x) ->
  J (hom_comp L M) = euclidean_linear_jacobian m (hom_comp L (P S)) * J M.
Proof.
move=> fixed.
have [u [orth frame]] := projection_grassmann_frame S.
have [j [hj hju]] := orthonormal_frame_map_exists hB orth.
pose D := hom_of_linear j.
pose Q := hom_of_linear (inner_adjoint (@euclidean_inner_productP R m) hB
  (@coordinate_basisP R m) j).
pose K := hom_comp Q M.
have fac : hom_comp D K = M.
  apply: hom_ext=> x; rewrite hom_compE /K hom_compE /D /Q !hom_of_linearE.
  by rewrite -(frame_projector_factor hju) -frame fixed.
have fac' : hom_comp L M = hom_comp (hom_comp L D) K.
  by apply: hom_ext=> x; rewrite !hom_compE -[D (K x)](hom_compE D K x) fac.
have jd : J D = 1 by apply: euclidean_orthogonal_top_jacobian_one; exact: hj.
have same := euclidean_top_middle_jacobian_compose K D.
rewrite fac jd mul1r in same.
by rewrite frame (jacobian_frame_projector_factor L hj hju) fac'
  euclidean_top_middle_jacobian_compose same.
Qed.
(** Source for [aer_jacobian_factor_differential]: blueprint
    lt:new-divergence, eq:lt:div:trace–eq:lt:div:euclid. Compute
    the differential on the line (I+tF)M using Allard (1972),
    2.4(1), p. 422. *)
Theorem aer_jacobian_factor_differential (S : G) (M : H) (F : Hom V V)
    (D : Hom H R^o) :
  (forall x, P S (M x) = M x) ->
  has_norm_differential ON abs [set L : H | injective L] J M D ->
  D (hom_comp F M) = J M * IP F (P S).
Proof.
move=> fixed dj.
have line : has_real_curve_derivative (fun t => J (M+t*:hom_comp F M)) 0
    (D (hom_comp F M)).
  have limit := norm_differential_directional_limit GO GA dj (hom_comp F M).
  move=> e he; have [d [hd near]] := limit e he.
  exists d; split=> // t ht; rewrite add0r scale0r addr0 mulrC.
  exact: (near _ ht).
have curve := real_curve_derivative_scale (J M) (allard_2_4_1 F S).
have eqn : (fun t => J (M+t*:hom_comp F M)) =
    (fun t => J M * euclidean_linear_jacobian m (hom_comp (Id+t*:F) (P S))).
  apply: funext=> t; rewrite mulrC -(aer_chart_factor _ fixed).
  congr (J _); apply: hom_ext=> x.
  by rewrite hom_compE !(linD (hom_eval_linear _)) !(linZ (hom_eval_linear _)) hom_compE.
by rewrite eqn in line; exact: (punctured_real_limit_unique line curve).
Qed.
End ChartJacobian.
