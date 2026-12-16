(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    Area formula on a finite rectifiable part of the carrier. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom EuclideanLinearJacobian Adjoint InnerProductLaws FiniteCoordinates
  HilbertFormCompactness NormDifferentialUP NormDifferentialEnlarge
  NormClassOneUP NormRegularity InnerClassOneCompactLipschitz
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialExteriorIsometricChart MeasureApproximateTangentUP MeasureApproximateJacobian
  HausdorffMeasure MeasureRestriction MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureAlmostEquality MeasureIntegralUP MeasureIntegralAlmostEquality
  PartialFunctionPrecomposition PartialFunctionPostcomposition PartialDensityProduct
  PartialMappingMultiplicity PartialZeroExtension ExtendedRealOrderTopology PartialMetricLipschitz
  CoveringFamilyUP LipschitzUP BorelFunctionUP BorelFunctionBasic
  PushforwardIntegral RestrictedIntegralIdentity MeasurableFunctionUP MeasurableGraphEquivalence
  RectifiableSetUP MeasureRectifiableSubset RectifiableAreaIntegrands RectifiableAreaFormula
  BVCurveMeasurable.
From Allard Require Import AllardGrassmann AllardRectifiableVarifolds AllardProjectionFormula
  AllardJacobians AllardRectifiableMapDifferentials AllardSetVarifold AllardTangentMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CarrierArea.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (@hausdorff_measure R X m).
Local Notation N := (inner_norm hB).
Variables (U A : set X) (p : X -> X) (D : X -> Hom E E).
Local Notation f := (partial_function_source_restrict A (partial_function_total p)).
Local Notation J x T := (euclidean_linear_jacobian m (hom_comp (D x) (set_val (T : G) : Hom E E))).
Local Notation mu := (measure_restrict H A).
Local Notation tangent := (@approximate_tangent_plane R n m mu).
Hypotheses (inside : A `<=` U)
  (diff : forall x, U x -> has_norm_differential N N U p x (D x)).

(** Source for [aer_tangent_jacobian]: blueprint lt:jacobian,
    eq:lt:jac:area. Apply Federer (1969), 3.2.16, pp. 253–254,
    to the restriction of p and use the frame of the approximate
    tangent plane to compute the exterior norm. *)
Lemma aer_tangent_jacobian (x : X) (T : G) :
  A x -> partial_function_graph tangent x T ->
  partial_function_graph (measure_approximate_jacobian mu m m f) x (J x T).
Proof.
move=> ax /approximate_tangent_planeE plane.
have ambient a (aa : A a) : has_norm_differential N N setT p a (D a).
  exact (@norm_differential_enlarge R E E N N U setT p a (D a) (subsetT U) (@diff a (inside aa))).
apply: (@allard_2_8_6_a_tangent_jacobian R m n n A p D ambient x _ ax).2.
have [u [s [_ frame isometry values [factor fixed]]]] :=
  orthogonal_projector_frame_map (projection_grassmannP T).
rewrite {1}frame (jacobian_frame_projector_factor (D x) isometry values).
apply: (@partial_exterior_isometric_chart_norm R m n n m (hom_of_linear s)
  (hom_comp (D x) (hom_of_linear s)) _ isometry)=> v w.
rewrite partial_function_source_restrict_graph /partial_function_total /= plane.
split.
- move=> [[y ty] hw].
  exists (inner_adjoint (@euclidean_inner_productP R m) hB (@coordinate_basisP R m) s y).
  by rewrite -factor ty.
move=> [a [<- hw]]; split=> //.
by exists (s a); exact: fixed.
Qed.
(** Source for [aer_carrier_area]: blueprint lt:jacobian,
    eq:lt:jac:area. Apply Federer (1969), 3.2.20, p. 256,
    on the actual domain A. The Borel representative of the
    integrand need only agree on fibres above A. *)
Theorem aer_carrier_area (g : X -> \bar R) (w : GB -> extended_real_line R) a :
  (m <= n)%N -> is_measure_m_rectifiable H m A -> measure_measurable H A ->
  is_metric_lipschitz A p -> is_borel_function w ->
  (forall x T, A x -> w (x,T) = (g (p x) * (J x T)%:E)%E) ->
  (is_measure_integral (set_varifold A) (partial_function_total w) a <->
   is_measure_integral H (rectifiable_area_target_integrand f g) a).
Proof.
move=> mn rect meas [L [_ [L0 lip]]] borel formula.
have mh := @hausdorff_measure_is_measure R X m.
have mm := measure_restrict_is_measure mh A.
have loc : @is_locally_rectifiable_set R n m A.
  split=> // K _; apply: measure_rectifiable_subset rect.
  by move=> x [].
have [T0 _] := @projection_grassmann_point R n m mn.
have [t [bt ae]] := set_tangent_borel_version T0 loc.
pose r (x : X) := ((x,t x) : GB).
pose W := partial_function_precompose r (partial_function_total w).
have mw : is_measure_measurable_function mu W.
  apply: (@measurable_function_graph_equivalent R X _ _ (partial_function_total (w \o r))).
    by [].
  exact: (borel_map_measure_measurable mm (locally_rectifiable_restrict_borel_regular loc)
    (borel_function_composition (graph_map_borel bt) borel)).
pose j := extended_measure_approximate_jacobian mu m m f.
pose source := partial_density_product (partial_function_postcompose f
  (fun y => (g y : extended_real_line R))) j.
have agrees : measure_almost_equal mu W source.
  apply: (measure_null_subset mh _ ae)=> x [ax bad]; split=> //.
  move=> [T [tx eqn]]; apply: bad.
  change (t x = T) in eqn.
  exists (w (r x)); split; first by [].
  apply/partial_density_product_graph.
  exists (g (p x)), (J x T)%:E; split.
  - by exists (p x); split=> //; split.
  split.
  - exists (J x T); split=> //; exact: aer_tangent_jacobian ax tx.
  by rewrite /r eqn formula.
have dom : partial_function_domain f = A.
  by rewrite partial_function_source_restrict_domain partial_function_total_domain setIT.
have bound : @is_partial_metric_lipschitz_bound R X X f L.
  by split=> // x y u v [ax <-] [ay <-]; apply: lip.
have area := @federer_3_2_20 R m n n A f mn rect meas dom (ex_intro _ L bound) g a.
have zero := @restricted_integral_zero_extension_iff R X H mh A source a meas.
rewrite (set_varifold_pushforward ae)
  -(@measure_pushforward_integral_iff R X GB mu mm r (partial_function_total w) mw a).
split.
- move=> hw; apply: area.1; apply: zero.1.
  exact: (measure_integral_almost_equal mm hw agrees).
move=> count.
exact: (measure_integral_almost_equal mm (zero.2 (area.2 count)) (measure_almost_equal_sym agrees)).
Qed.
End CarrierArea.
