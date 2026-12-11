(** Allard (1972), proof of 5.1(1), p. 445.
    For a radial test with scalar derivative supported away
    from zero, express its first variation both as the
    integral of its projected divergence and through 4.3(2). *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets functions reals constructive_ereal topology normedtype subtype_topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerProductUP Bilinear FiniteCoordinates Hom HomInner
  HilbertFormCompactness NormDifferentialUP NormDifferentialDirectional InnerNormDifferential
  NormHigherCurveDerivativeUP TensorUP RadonMeasureUP MeasureIntegralUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardOrthogonalProjectors
  AllardHomInnerProduct AllardFirstVariation AllardFirstVariationFunctional AllardFirstVariationRepresentation
  AllardRadialTestDivergence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialFirstVariation.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation inner := (@euclidean_inner_product R n).
Local Notation hN := (inner_norm_real_norm P).
Local Notation basis := (@coordinate_basisP R n).
Local Notation GB := (grassmann_bundle R n k).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation abs := (fun t : R^o => `|t|).

Definition radial_tangent_term (z : GB) : R :=
  (N z.1)^-1 * (N ((set_val z.2 : Hom E E) z.1))^+2.

Definition radial_normal_term (z : GB) : R :=
  (N z.1)^-1 * (N ((Id-(set_val z.2 : Hom E E)) z.1))^+2.

(** The relation A+B=|x| in Allard's proof of 5.1(1). *)
Theorem allard_radial_tangent_normal_sum (z : GB) :
  radial_tangent_term z + radial_normal_term z = N z.1.
Proof.
pose x : E := z.1.
pose S : Hom E E := set_val z.2.
have is_S := projection_grassmannP z.2.
have squares : N (S x)^+2 + N ((Id-S) x)^+2 = N x^+2.
  rewrite !inner_norm_sqr (linB (hom_eval_linear x)) hom_of_linearE.
  rewrite (bilBl (inner_bilinear P)) !(bilBr (inner_bilinear P)).
  change (inner (S x) (S x) +
    (inner x x - inner x (S x) - (inner (S x) x - inner (S x) (S x))) = inner x x).
  have pair := allard_2_3_1 is_S x x.
  rewrite (inner_symmetric P x (S x)) pair.
  ring.
rewrite /radial_tangent_term /radial_normal_term -/x -/S -mulrDr squares.
case: (eqVneq x 0)=> [->|nonzero].
  by rewrite inner_norm0 invr0 mul0r.
have radius_nonzero : N x != 0 by rewrite inner_norm_eq0.
by rewrite expr2 mulrA mulVf // mul1r.
Qed.

Lemma allard_radial_divergence (theta theta' : R^o -> R^o) (Dg : E -> Hom E E) (r : R) :
  0 < r -> (forall t : R, 0 <= t < r -> theta t = theta 0) ->
  (forall t, has_norm_differential abs abs setT theta t (scalar_coefficient_linear_map (theta' t))) ->
  is_first_variation_test_field setT (fun y => (theta (N y) : R) *: y) Dg ->
  forall z : GB, @simplified_first_variation_integrand R n k Dg z =
    theta' (N z.1) * radial_tangent_term z + k%:R * theta (N z.1).
Proof.
move=> rp constant_theta scalar_diff radial_test z.
pose g : E -> E := fun y => (theta (N y) : R) *: y.
pose x : E := z.1.
pose S : Hom E E := set_val z.2.
have is_S : is_orthogonal_projector P basis k S := set_valP z.2.
have actual := test_field_differential radial_test x.
rewrite /simplified_first_variation_integrand /radial_tangent_term -/x -/S.
case: (eqVneq x 0)=> [at_zero|nonzero].
- have known := @allard_radial_test_differential_origin R n theta r rp constant_theta.
  rewrite at_zero in actual *.
  have -> := @norm_differential_unique R E E N N hN hN setT g 0 _ _ actual known.
  rewrite (bilZl (inner_bilinear (hom_inner_productP P P basis))).
  by rewrite (allard_2_3_3 is_S).1 inner_norm0 invr0 !mul0r mulr0 add0r mulrC.
- have known := @allard_radial_test_differential R n theta x _ nonzero (scalar_diff (N x)).
  have -> := @norm_differential_unique R E E N N hN hN setT g x _ _ actual known.
  change (hom_inner P P basis
      ((theta (N x) : R) *: Id + ((1:R) * theta' (N x)) *:
        rank_one_map (inner_norm_gradient P x) x) S =
      theta' (N x) * ((N x)^-1 * (N (S x))^+2) + k%:R * theta (N x)).
  by rewrite mul1r (@allard_radial_test_divergence R n k S x _ _ is_S).
Qed.

Theorem allard_radial_first_variation_integrals_with_polar_field (V : set GB -> \bar R)
    (eta : E -> E) :
  is_varifold V ->
  (forall g Dg, is_first_variation_test_field setT g Dg ->
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x : X => inner (g x) (eta x))) (first_variation V Dg)%:E) ->
    forall (theta theta' : R^o -> R^o) (Dg : E -> Hom E E) (r : R),
      0 < r -> (forall t : R, 0 <= t < r -> theta t = theta 0) ->
      (forall t, has_norm_differential abs abs setT theta t
        (scalar_coefficient_linear_map (theta' t))) ->
      is_first_variation_test_field setT (fun y => (theta (N y) : R) *: y) Dg ->
      let a := first_variation V Dg in
      is_measure_integral V
        (real_total_integrand (fun z : GB =>
          theta' (N z.1) * radial_tangent_term z + k%:R * theta (N z.1))) a%:E /\
      is_measure_integral (total_first_variation V)
        (real_total_integrand (fun x : X => theta (N x) * inner x (eta x))) a%:E.
Proof.
move=> is_V representation theta theta' Dg r rp constant_theta scalar_diff radial_test /=.
pose g : E -> E := fun y => (theta (N y) : R) *: y.
have first_integral := first_variation_integral is_V radial_test.
have second_integral := representation g Dg radial_test.
split.
- apply: (measure_integral_graph_equivalent _ first_integral)=> z v.
  by rewrite !real_total_integrand_graph (allard_radial_divergence rp constant_theta scalar_diff radial_test).
- apply: (measure_integral_graph_equivalent _ second_integral)=> x v.
  by rewrite !real_total_integrand_graph /g (inner_scalel P).
Qed.

Theorem allard_radial_first_variation_integrals (V : set GB -> \bar R) :
  is_varifold V -> is_radon_measure (total_first_variation V) ->
  exists eta : E -> E,
    forall (theta theta' : R^o -> R^o) (Dg : E -> Hom E E) (r : R),
      0 < r -> (forall t : R, 0 <= t < r -> theta t = theta 0) ->
      (forall t, has_norm_differential abs abs setT theta t
        (scalar_coefficient_linear_map (theta' t))) ->
      is_first_variation_test_field setT (fun y => (theta (N y) : R) *: y) Dg ->
      let a := first_variation V Dg in
      is_measure_integral V
        (real_total_integrand (fun z : GB =>
          theta' (N z.1) * radial_tangent_term z + k%:R * theta (N z.1))) a%:E /\
      is_measure_integral (total_first_variation V)
        (real_total_integrand (fun x : X => theta (N x) * inner x (eta x))) a%:E.
Proof.
move=> is_V radon_variation.
have [eta [_ _ _ representation]] := allard_4_3_2 is_V radon_variation.
exists eta; exact: (allard_radial_first_variation_integrals_with_polar_field is_V representation).
Qed.

End RadialFirstVariation.
