(** MK2, Lemma 9.13, eq:dc:minimal. Test the graph first
    variation against a scalar test multiplied by one vertical
    basis vector. The area formula gives the corresponding
    weighted scalar mean-curvature integral on the base. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws FiniteCoordinates CoordinateProjection EuclideanLinearMaps InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormDifferentialUP Distributions HausdorffMeasure
  EuclideanLebesgueDimensions EuclideanJacobianMeasurable LipschitzUP MeasureUP
  MeasureSubsetIntegral MeasureIntegralGraphEquivalence SummableRealFunctionUP PartialFunctionUP PartialZeroExtension
  RealMetricBackground TangentConeUP AdjointUP.
From Allard Require Import AllardFiniteMeanCurvature.
From Simon1983 Require Import ChartAreaPullback ChartMeanCurvatureIntegral.
From MK2 Require Import DecayComparisonNormal DecayComparisonWeakCurvature.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonVerticalTests.
Variables (R : realType) (k l n : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation H := (@hausdorff_measure R (X n) k).
Variables (A : set (X k)) (w : X k -> X n) (p : Hom (E n) (E k)).
Variables (q : Hom (E n) (E l)) (i : Hom (E l) (E n)).
Variables (J : X k -> R) (h : X n -> E n).
Hypothesis hA : forall x, A x -> norm_domain_interior (N k) A x.
Local Notation Test := (@distribution_test_space R (E k) R^o _ _ (hN k) hAbs A hA).
Local Notation value := (@distribution_test_value R (E k) R^o _ _ (hN k) hAbs A hA).

Theorem mk2_9_13_comparison_vertical_test_integral (j : 'I_l) (theta : Test)
    (divergence tangent : X n -> R) :
  is_metric_lipschitz setT w -> measure_measurable L A ->
  (forall x, A x -> p (w x) = x) ->
  (forall x, A x -> partial_function_graph (extended_euclidean_jacobian w) x (J x)%:E) ->
  (forall b c, P n (i b) c = P l b (q c)) ->
  (forall z, (w @` A) z -> divergence z = tangent z -
    P n (i (value theta (p z) *: @coordinate_basis R l j)) (h z)) ->
  is_measure_subset_integral H (w @` A) (real_total_integrand divergence) 0%E ->
  is_measure_subset_integral H (w @` A) (real_total_integrand tangent) 0%E ->
  is_measure_subset_integral L A
    (real_total_integrand (fun x => (J x * q (h (w x)) j) * value theta x)) 0%E.
Proof.
move=> lipschitz measurable section jacobian adjoint split_at div_zero tan_zero.
pose pairing z := P n (i (value theta (p z) *: @coordinate_basis R l j)) (h z).
have integral := @simon_7_6_zero_first_variation_mean_curvature R (X n) H (w @` A)
  divergence tangent pairing (@hausdorff_measure_is_measure R (X n) k) split_at div_zero tan_zero.
have injective_chart x y : A x -> A y -> w x = w y -> x = y.
  by move=> Ax Ay eq; rewrite -(section x Ax) -(section y Ay) eq.
have pulled := (@simon_7_1_chart_area_pullback R k n w A J pairing 0%E
  lipschitz measurable injective_chart jacobian).1 integral.
have agrees x : A x -> pairing (w x) * J x = (J x * q (h (w x)) j) * value theta x.
  move=> Ax; rewrite /pairing (section x Ax) adjoint (bilZl (inner_bilinear (IP l))).
  rewrite (inner_symmetric (IP l) (@coordinate_basis R l j)) euclidean_inner_basis.
  change ((value theta x * q (h (w x)) j)*J x = (J x * q (h (w x)) j) * value theta x).
  by ring.
apply: (@measure_integral_graph_equivalent R (X k) L _ _ 0%E _ pulled)=> x y.
case: (pselect (A x))=> Ax.
- by rewrite !(partial_function_zero_extension_on _ _ _ Ax) !real_total_integrand_graph agrees.
- by rewrite !partial_function_zero_extension_off.
Qed.

Theorem mk2_9_13_comparison_curvature_zero_of_variation
    (j : Hom (E k) (E n)) (D : E k -> Hom (E k) (E l)) :
  is_metric_lipschitz setT w -> measure_measurable L A ->
  (forall x, A x -> p (w x) = x) ->
  (forall x, A x -> partial_function_graph (extended_euclidean_jacobian w) x (J x)%:E) ->
  (forall x, A x -> 0 < J x) ->
  is_adjoint (P l) (P n) (hom_as_linear i) (hom_as_linear q) ->
  (forall z, z = j (p z)+i (q z)) ->
  (forall x, A x -> forall y, norm_tangent_cone (N n) (w @` A) (w x) (j y+i (D x y))) ->
  (forall z, (w @` A) z -> @allard_is_finite_mean_curvature R n k (w @` A) z (h z)) ->
  (forall k' (x : X k), A x ->
    (fun y : X k => (J y * q (h (w y)) k' : real_line_metric R)) @ nbhs x -->
      (J x * q (h (w x)) k' : real_line_metric R)) ->
  (forall k' (theta : Test), exists (divergence tangent : X n -> R),
    [ /\ (forall z, (w @` A) z -> divergence z = tangent z -
      P n (i (value theta (p z) *: @coordinate_basis R l k')) (h z)),
      is_measure_subset_integral H (w @` A) (real_total_integrand divergence) 0%E &
      is_measure_subset_integral H (w @` A) (real_total_integrand tangent) 0%E ]) ->
  forall z, (w @` A) z -> h z = 0.
Proof.
move=> lipschitz measurable section jacobian positive adjoint split_coordinates graph_tangent mean
  continuous_density first_variation z [x Ax <-].
have pointwise_adjoint b c : P n (i b) c = P l b (q c) := esym (adjoint b c).
have integrals k' theta := first_variation k' theta.
have weak k' theta : is_measure_subset_integral L A
    (real_total_integrand (fun y => (J y * q (h (w y)) k') * value theta y)) 0%E.
  have [divergence [tangent [split_at div_zero tan_zero]]] := integrals k' theta.
  exact: (@mk2_9_13_comparison_vertical_test_integral k' theta divergence tangent lipschitz measurable section jacobian
    pointwise_adjoint split_at div_zero tan_zero).
have vertical_zero := @mk2_9_13_weak_vertical_curvature_zero R k l A hA J
  (fun y => q (h (w y))) positive continuous_density weak x Ax.
have at_graph : (w @` A) (w x) by exists x.
exact: (@mk2_9_13_comparison_normal_zero R n k l p q j i (w @` A) (w x) (D x) (h (w x))
  adjoint split_coordinates (graph_tangent x Ax) (mean _ at_graph) vertical_zero).
Qed.

End DecayComparisonVerticalTests.
