(** Menne (2012), 2.6, p. 13. The nonparametric area differential
    along a vertical variation of a linear graph. The area is the
    exterior norm of the graph differential as in Federer 5.1.9. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals poly matrix ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearMaps EuclideanBlockLinear EuclideanBlockLinearMaps
  EuclideanTopExteriorVolume EuclideanLinearJacobian ExteriorFrameUnitNorm
  FiniteExteriorPowers ParametricAreaIntegrand NonparametricAreaIntegrand
  RealNormUP NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialAffineLine NormHigherCurveDerivativeUP.
From Simon1983 Require Import TangentialChartTrace.
From Menne2012 Require Import GraphVariationDeterminant GraphVariationCoordinates GraphVariationAreaDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GraphVariationEnergy.
Variables (R : realType) (m n : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation W := (R_n R (m+n)).
Local Notation p := (@euclidean_first_block_map R m n).
Local Notation G L := (@euclidean_first_injection_map R m n +
  hom_comp (@euclidean_last_injection_map R m n) L).
Local Notation area := (nonparametric_integrand (@parametric_area_integrand R (m+n) m) (0 : W)).
Local Notation mat := (@menne2012_2_6_matrix R).
Local Notation abs := (fun t : R^o => `|t|).

Lemma menne2012_2_6_graph_linear_area (L : Hom X Y) :
  area L = euclidean_linear_jacobian m (G L).
Proof.
by rewrite /nonparametric_integrand /parametric_integrand_on_maps /parametric_area_integrand
  euclidean_top_exterior_volume_scale euclidean_top_product_unit_norm mulr1.
Qed.

Lemma menne2012_2_6_graph_linear_area_positive (L : Hom X Y) : 0 < area L.
Proof.
rewrite menne2012_2_6_graph_linear_area; apply/euclidean_linear_jacobian_top_positive.
have left_inverse : cancel (G L) p.
  move=> x; rewrite hom_addE hom_compE (linD (hom_linear p)).
  change (@euclidean_first_block R m n (@euclidean_first_injection R m n x) +
    @euclidean_first_block R m n (@euclidean_last_injection R m n (L x)) = x).
  by rewrite euclidean_first_block_injectionK euclidean_first_block_last_injection addr0.
exact: can_inj left_inverse.
Qed.

Local Notation Gram L := (1%:M+(mat L)^T *m mat L).

Lemma menne2012_2_6_graph_area_gram (L : Hom X Y) :
  (area L)^+2 = \det (Gram L).
Proof.
rewrite menne2012_2_6_matrix_graph_gram; exact: nonparametric_area_determinant.
Qed.

Theorem menne2012_2_6_vertical_graph_area_differential (L H : Hom X Y) :
  has_norm_differential abs abs setT (fun t => area (L+t *: H)) 0
    (@scalar_coefficient_linear_map R R^o
      (area L * \tr (invmx (Gram L) *m ((mat L)^T *m mat H)))).
Proof.
pose A := Gram L.
pose B := (mat H)^T *m mat L + (mat L)^T *m mat H.
pose D := (mat H)^T *m mat H.
pose P := \det (menne2012_2_6_matrix_polynomial A B D).
have evaluate t : P.[t] = \det (Gram (L+t *: H)).
  rewrite /P -horner_evalE -det_map_mx; congr (\det _).
  have evaluation : map_mx (horner_eval t) (menne2012_2_6_matrix_polynomial A B D) = A+t *: B+t^+2 *: D.
    apply/matrixP=> i j.
    rewrite mxE.
    change ((menne2012_2_6_matrix_polynomial A B D i j).[t] = (A+t *: B+t^+2 *: D) i j).
    rewrite /menne2012_2_6_matrix_polynomial !mxE.
    by rewrite !hornerD !hornerM !hornerC !hornerX ?hornerXn ?expr2.
  rewrite evaluation /A /B /D menne2012_2_6_matrix_add menne2012_2_6_matrix_scale.
  have transpose : (mat L + t *: mat H)^T = (mat L)^T + t *: (mat H)^T.
    by apply/matrixP=> i j; rewrite !mxE.
  rewrite transpose !mulmxDl !mulmxDr -!scalemxAl -!scalemxAr scalerA.
  by apply/matrixP=> i j; rewrite !mxE expr2; ring.
have positive t : 0 < P.[t].
  rewrite evaluate -menne2012_2_6_graph_area_gram.
  exact: exprn_gt0 _ (menne2012_2_6_graph_linear_area_positive (L+t *: H)).
have derivative := @menne2012_2_6_sqrt_gram_differential R m A B D positive.
have value t : Num.sqrt P.[t] = area (L+t *: H).
  rewrite evaluate -menne2012_2_6_graph_area_gram sqrtr_sqr ger0_norm //.
  exact: ltW (menne2012_2_6_graph_linear_area_positive (L+t *: H)).
have root : Num.sqrt (\det A) = area L.
  rewrite /A -menne2012_2_6_graph_area_gram sqrtr_sqr ger0_norm //.
  exact: ltW (menne2012_2_6_graph_linear_area_positive L).
have symmetric : (invmx A)^T = invmx A.
  by rewrite trmx_inv /A linearD /= trmx1 trmx_mul trmxK.
have factor := @simon_7_1_gram_variation_trace R m n (mat L) (mat H) (invmx A) symmetric.
have coefficient : (Num.sqrt (\det A)/2)*\tr (invmx A *m B) =
    area L * \tr (invmx A *m ((mat L)^T *m mat H)).
  rewrite /B factor root.
  have two_nonzero : (2:R) != 0 by rewrite gt_eqF ?ltr0n.
  by rewrite mulrA (divfK two_nonzero).
rewrite coefficient in derivative.
exact: (@norm_differential_domain_agreement R R^o R^o abs abs
  (@scalar_absolute_value_norm R) setT _ _ 0 _ (fun t _ => value t) derivative).
Qed.

Corollary menne2012_2_6_graph_area_differential_value
    (N : Hom X Y -> R) (L H : Hom X Y) (F : Hom (Hom X Y) R^o) :
  is_real_norm N -> has_norm_differential N abs setT area L F ->
  F H = area L * \tr (invmx (Gram L) *m ((mat L)^T *m mat H)).
Proof.
move=> hN differential.
have at_zero : has_norm_differential N abs setT area (L+(0:R) *: H) F.
  by rewrite scale0r addr0.
have path := @norm_differential_along_affine_line R (Hom X Y) R^o N abs hN
  (@scalar_absolute_value_norm R) setT area L H 0 F at_zero.
have vertical := menne2012_2_6_vertical_graph_area_differential L H.
have same := @norm_differential_unique R R^o R^o abs abs
  (@scalar_absolute_value_norm R) (@scalar_absolute_value_norm R) setT _ 0 _ _ path vertical.
have at_one := congr1 (fun D : Hom R^o R^o => D 1) same.
rewrite hom_compE in at_one.
change (F (1 *: H) = 1 * (area L * \tr (invmx (Gram L) *m ((mat L)^T *m mat H)))) in at_one.
by rewrite scale1r mul1r in at_one.
Qed.

End GraphVariationEnergy.
