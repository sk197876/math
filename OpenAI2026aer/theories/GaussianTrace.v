(** OpenAI (2026), Lemma 2.9. The divergence of the Gaussian field
    and the contraction with an endomorphism of the base. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormDifferentialScalarProduct InnerMetric InnerNorm InnerCauchy
  InnerNormInequalities GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws TraceDefinition TraceCyclic HomInnerCoordinates
  HomInnerTrace OrthonormalFamilies FiniteCoordinates EuclideanHomOperator.
From Allard Require Import AllardHomInnerProduct.
From Federer Require Import NormOperatorNormUP ContinuousOperatorUP.
From OpenAI2026aer Require Import GaussianKernel GaussianDifferentiation GaussianField.

From Allard Require Import AllardOrthogonalProjectors.

From Federer Require Import OrthonormalBilinearCoordinates OrthonormalParseval.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianTrace.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_m _)
  (@coordinate_basis R m) basis).
Local Notation Id := (hom_of_linear (linear_id V)).
Local Notation orth := (@coordinate_basis_orthonormal R m).
Local Notation ON := (@euclidean_operator_norm R m m).

(** Source for [aer_gaussian_contraction]: blueprint lt:gaussian.
    Expand in the coordinate basis. The second term is the trace
    of the product with an operator of rank at most one. *)
Lemma aer_gaussian_contraction (A D : H) (u : V) (g : R) :
  (forall v, D v = g *: (v - B u v *: u)) ->
  tr (hom_comp A D) = g * (tr A - B u (A u)).
Proof.
move=> rule.
rewrite !(trace_orthonormal hB basis basis orth)
  (@orthonormal_basis_bilinear_coordinates R V B hb _ _ orth basis u (A u))
  -sumrB mulr_sumr.
apply: eq_bigr=> i _.
by rewrite hom_compE rule (linZ (hom_linear A)) (linB (hom_linear A))
  (linZ (hom_linear A)) (inner_scalel hB) (bilBl hb) (inner_scalel hB)
  !(orthonormal_basis_inner_coordinate hB orth basis).
Qed.

(** Source for [aer_base_dimension_trace]: blueprint lt:gaussian,
    trace of the identity on the parameter space. *)
Lemma aer_base_dimension_trace : tr Id = m%:R.
Proof.
rewrite (trace_orthonormal hB basis basis orth).
transitivity (\sum_(i < m) (1 : R)).
- apply: eq_bigr=> i _.
  change (B (coordinate_basis R i) (coordinate_basis R i) = 1).
  by rewrite orth eqxx.
by rewrite sumr_const card_ord.
Qed.
Variables (x : X) (s : R).
Local Notation G := (@aer_gaussian R X x s m).
Local Notation u := (@aer_gaussian_direction R m x s).
Local Notation Y := (@aer_gaussian_field R m x s).
Hypothesis sp : 0 < s.

(** Source for [aer_gaussian_divergence]: blueprint lt:gaussian.
    The coordinate divergence equals the negative logarithmic
    derivative in the scale variable. *)
Lemma aer_gaussian_divergence (y : X) (D : H) :
  has_norm_differential N N setT Y y D ->
  tr D = -(@aer_gaussian_rate R X x m s y).
Proof.
move=> dy.
have [_ [L [dl rule]]] := aer_gaussian_field_derivative x s.
have eqn := norm_differential_unique GN GN dy (norm_class_one_differential dl I).
have same : hom_comp Id (L y) = L y by apply: hom_ext=> v.
have t := aer_gaussian_contraction Id (rule y).
rewrite same aer_base_dimension_trace in t.
change (tr (L y) = G y * (m%:R - B (u y) (u y))) in t.
by rewrite eqn t -(inner_norm_sqr hB (u y)) (aer_gaussian_direction_norm x y sp)
  /aer_gaussian_rate; ring.
Qed.

(** Source for [aer_gaussian_trace]: blueprint eq:lt:gaussian-curved.
    Apply the contraction to the differential of the spatial field. *)
Lemma aer_gaussian_trace (y : X) (D A : H) :
  has_norm_differential N N setT Y y D ->
  tr (hom_comp A D) = G y * (tr A - B (u y) (A (u y))).
Proof.
move=> dy.
have [_ [L [dl rule]]] := aer_gaussian_field_derivative x s.
rewrite (norm_differential_unique GN GN dy (norm_class_one_differential dl I)).
exact: (aer_gaussian_contraction A (rule y)).
Qed.
(** Source for [aer_gaussian_field_bound]: blueprint
    eq:lt:gaussian-curved, last assertion of the proof. *)
Lemma aer_gaussian_field_bound (y : X) :
  s <= 1 -> N (Y y) <= G y * (1 + N (u y)^+2).
Proof.
move=> s1.
have gp := aer_gaussian_positive x m sp y.
rewrite /aer_gaussian_field inner_normZ (gtr0_norm gp) ler_pM2l //.
have same : N (y-x) = s * N (u y).
  rewrite (aer_gaussian_direction_norm x y sp) inner_metric_distanceE -opprB
    inner_normN mulrC divfK //; exact: lt0r_neq0.
rewrite same; have np := inner_norm_nonnegative hB (u y).
have nn := sqr_ge0 (N (u y) - 1).
by nra.
Qed.

(** Source for [aer_gaussian_derivative_bound]: blueprint
    eq:lt:gaussian-curved. The operator norm is estimated before
    contraction with the tilt. *)
Lemma aer_gaussian_derivative_bound (y : X) (D : H) :
  has_norm_differential N N setT Y y D ->
  ON D <= G y * (1 + N (u y)^+2).
Proof.
move=> dy.
have [_ [L [dl rule]]] := aer_gaussian_field_derivative x s.
have gp := aer_gaussian_positive x m sp y.
rewrite (norm_differential_unique GN GN dy (norm_class_one_differential dl I)).
apply: (norm_operator_least
  (continuous_operator_norm_laws (@euclidean_hom_operator_space R m m) (L y))).
- exact (mulr_ge0 (ltW gp) (addr_ge0 ler01 (sqr_ge0 _))).
move=> v; rewrite rule inner_normZ (gtr0_norm gp) -[leRHS]mulrA (ler_pM2l gp).
apply: (le_trans (inner_norm_triangle hB _ _)).
rewrite inner_normN inner_normZ mulrDl mul1r lerD2l expr2 [leRHS]mulrAC.
exact: (ler_wpM2r (inner_norm_nonnegative hB _) (inner_cauchy hB _ _)).
Qed.
End GaussianTrace.
