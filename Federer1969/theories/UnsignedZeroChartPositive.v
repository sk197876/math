(** Degree-zero endpoint check for Federer (1969),
    4.1.28(3), p. 385. An unsigned compact
    subset of R^0 is empty or its sole
    point. Consequently an exact original unsigned
    chart is zero or a positive unit Dirac.
    This supports a qualification of the printed
    all-degree equivalence, rather than an additional
    assertion printed by Federer. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import SimpleZeroDegree
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormRegularityOperations InnerNorm HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct ZeroDimensionalCoefficients
  GradedComponents ExteriorGrading ExteriorPowers ExteriorAlgebra FiniteExteriorPowers
  AlternatingForms AlternatingZero AlternatingPairing CurrentDiracDensity CurrentDirac
  CurrentSpaces CurrentPointEvaluation CurrentOpenRestriction CurrentCompactInclusionRestriction
  CurrentCharacteristicDensity CurrentDensityAction EuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicCurrent EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  PointMassMeasure PointMassIntegral MeasureUP MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP
  CharacteristicFunctionUP CharacteristicFunctionSealed SmoothCompactSet
  LipschitzUP LipschitzBasic FlatCurrentsUP CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentCompactLipschitzPushforwardSmooth CurrentCompactPushforwardAlgebra
  CurrentCompactElementaryPushforwards CurrentFlatPushforwardZero CurrentEvaluation UnsignedCurrentChartUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [euclidean_zero_characteristic_point]:
    the actual R^0 Euclidean characteristic current
    has exactly the unsigned point coefficient. This
    is the registered point-mass integral and exterior
    empty-product convention, not a new current.
    Degree-zero comparison with Federer 4.1.28(3), p. 385. *)
Theorem euclidean_zero_characteristic_point
    (R : realType) (h2 : (1+1:R)!=0) (A : set (R_n R 0%N))
    (hA : measure_measurable (@euclidean_lebesgue_measure R 0%N) A) :
  @euclidean_characteristic_current R h2 0%N A hA=
    (@CharacteristicFunction.value R (R_n R 0%N) A 0)*:
    @dirac_current R h2 0%N (fun _ => True)
      (fun x (_ : True) => norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R 0%N)) x) 0.
Proof.
pose X := R_n R 0%N.
pose Full := fun _ : X => True.
pose hFull := fun (x : X) (_ : True) => norm_full_domain_interior
  (inner_norm (@euclidean_inner_productP R 0%N)) x.
pose top := e_lambda (@coordinate_basis R 0%N) (ord_tuple 0%N).
pose chi := @CharacteristicFunction.value R X A.
have hTop : top=@current_scalar_multivector_unit R 0%N.
  apply: val_inj; change (component_val top=
    component_val (@current_scalar_multivector_unit R 0%N)).
  by rewrite /top /current_scalar_multivector_unit e_lambdaE zeroth_inclusion_val
    /exterior_scalar /= scale1r enum_ord0 /= exterior_word_nil.
apply: (@current_values_extensional R h2 0%N 0%N Full hFull)=> phi.
pose k := fun x : X => chi x*zero_form_value (@current_test_value R h2 0%N Full hFull 0%N phi x).
have hI := @current_characteristic_density_action R h2 0%N 0%N
  (@euclidean_lebesgue_measure R 0%N) (@euclidean_lebesgue_is_measure R 0%N)
  (@euclidean_distribution_measure_borel R 0%N)
  (@euclidean_distribution_measure_compact_finite R 0%N) A hA top phi.
have hIntegrand : (fun x : X => pairing (chi x*:top)
    (@current_test_value R h2 0%N Full hFull 0%N phi x))=k.
  apply: funext=> x; rewrite hTop (bilZl (@pairing_bilinear R X R^o 0%N))
    current_scalar_multivector_unit_pairing; by [].
rewrite hIntegrand in hI.
have hPoint := @point_mass_real_integral R X 0 k.
have hValue := EFin_inj (measure_integral_unique hI hPoint).
rewrite linearZ hom_scaleE dirac_current_evaluation.
exact: hValue.
Qed.

(** Source for [unsigned_zero_chart_zero_or_point]:
    every exact original unsigned R^0-source chart
    is zero or a positive unit Dirac, the
    endpoint needed to qualify condition (3) of
    4.1.28, p. 385. No exact-chart
    claim is made about a merely approximated T. *)
Theorem unsigned_zero_chart_zero_or_point
    (R : realType) (h2 : (1+1:R)!=0) n
    (U : set (R_n R n))
    (hU : forall y, U y -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U y)
    (Q : @current_space R h2 n U hU 0%N) :
  @is_unsigned_current_chart R h2 n 0%N U hU Q ->
  Q=0 \/ exists y : R_n R n, U y /\ Q=@dirac_current R h2 n U hU y.
Proof.
move=> [Z [hZ [A [hA [f [hImage [hLip [hFlat hValue]]]]]]]].
pose X := R_n R 0%N.
pose NX := inner_norm (@euclidean_inner_productP R 0%N).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R 0%N).
pose Y := R_n R n.
pose NY := inner_norm (@euclidean_inner_productP R n).
pose hNY := inner_norm_real_norm (@euclidean_inner_productP R n).
pose Full := fun _ : X => True.
pose hFull := fun (x : X) (_ : True) => norm_full_domain_interior NX x.
pose Source := @open_euclidean_characteristic_current R h2 0%N Z hZ (smooth_compact_carrier A) hA.
pose hLocal := @metric_lipschitz_is_local R (real_norm_metric_space hNX)
  (real_norm_metric_space hNY) Z f hLip.
pose restrict := @current_open_restriction R h2 0%N 0%N Z Full hZ hFull
  (fun _ _ => Logic.I).
pose delta := @dirac_current R h2 0%N Full hFull 0.
pose c := @CharacteristicFunction.value R X (smooth_compact_carrier A) 0.
have hLinear : restrict (c *: delta) = c *: restrict delta :=
  linZ (hom_linear restrict) c delta.
have hDirac : restrict delta = @dirac_current R h2 0%N Z hZ 0 :=
  @current_open_restriction_dirac R h2 0%N Z Full hZ hFull (fun _ _ => Logic.I) 0.
have hSource : Source = @CharacteristicFunction.value R X (smooth_compact_carrier A) 0 *:
    @dirac_current R h2 0%N Z hZ 0.
  exact (eq_trans (congr1 (fun T => restrict T)
    (@euclidean_zero_characteristic_point R h2 (smooth_compact_carrier A) hA))
    (eq_trans hLinear (congr1 (fun T => c *: T) hDirac))).
case: (pselect (smooth_compact_carrier A 0))=> hAZero.
- right; exists (f 0); split; first exact: (@hImage 0 (smooth_compact_in_domain A 0 hAZero)).
  rewrite (characteristic_on_set (@CharacteristicFunction.laws R X (smooth_compact_carrier A)) hAZero)
    scale1r in hSource.
  have hSmooth : norm_class_all_orders hNX hNY Z f.
    move=> k; apply: (@norm_class_domain_agreement R X Y NX NY hNX hNY Z
      (fun _ => f 0) f k).
    - move=> x _; by rewrite (zero_coordinate_vector x).
    - exact: (@norm_class_constant R X Y NX NY hNX hNY Z (f 0) k hZ).
  have [K hK] := hFlat.
  pose hCompact := @flat_supported_current_compact R h2 0%N 0%N Z hZ K Source hK.
  have hPointCompact : @compact (real_norm_metric_space hNX)
      (@current_support R h2 0%N Z hZ 0%N (@dirac_current R h2 0%N Z hZ 0)).
    by rewrite -hSource.
  have hQ := (@CurrentFlatLipschitzPushforward.laws R h2 0%N n 0%N Z U hZ hU
    f hImage hLocal Source hFlat).2 K hK.
  have hSmoothImage := @current_compact_lipschitz_image_smooth R h2 0%N n 0%N
    Z U hZ hU f hImage hLocal K Source hK hSmooth _ hQ.
  have hChanged := @current_compact_map_pushforward_congruence R h2 0%N n Z U hZ hU
    f hImage hSmooth 0%N Source (@dirac_current R h2 0%N Z hZ 0)
    hCompact hPointCompact hSource.
  have hDiracImage := @current_compact_map_dirac_image R h2 0%N n Z U hZ hU f hImage
    hSmooth 0 (smooth_compact_in_domain A 0 hAZero) hPointCompact.
  exact: eq_trans (esym hValue) (eq_trans hSmoothImage (eq_trans hChanged hDiracImage)).
- left.
  rewrite (characteristic_off_set (@CharacteristicFunction.laws R X (smooth_compact_carrier A)) hAZero)
    scale0r in hSource.
  have hFlatZero : @is_flat_current R h2 0%N 0%N Z hZ 0 by rewrite -hSource.
  have hChange := @current_flat_lipschitz_pushforward_congruence R h2 0%N n 0%N
    Z U hZ hU f hImage hLocal Source 0 hFlat hFlatZero hSource.
  have hZero := @current_flat_lipschitz_pushforward_zero R h2 0%N n 0%N
    Z U hZ hU f hImage hLocal hFlatZero.
  exact: eq_trans (esym hValue) (eq_trans hChange hZero).
Qed.

(** Source for [unsigned_zero_chart_positive_action]:
    a fixed original nonnegative zero-form test
    is nonnegative on every exact unsigned chart.
    This is the estimate that must be combined
    with the original mass error to test the
    approximate, rather than exact, condition (3).
    Degree-zero comparison with Federer 4.1.28(3), p. 385. *)
Theorem unsigned_zero_chart_positive_action
    (R : realType) (h2 : (1+1:R)!=0) n
    (U : set (R_n R n))
    (hU : forall y, U y -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U y)
    (Q : @current_space R h2 n U hU 0%N)
    (phi : @current_test_space R h2 n U hU 0%N) :
  @is_unsigned_current_chart R h2 n 0%N U hU Q ->
  (forall y, U y -> 0<=zero_form_value (@current_test_value R h2 n U hU 0%N phi y)) ->
  0<=@current_value R h2 n U hU 0%N Q phi.
Proof.
move=> hChart hPositive.
have [->|[y [hy ->]]] := @unsigned_zero_chart_zero_or_point R h2 n U hU Q hChart.
- by rewrite (linear0 (@current_value R h2 n U hU 0%N)) hom_zeroE.
- rewrite dirac_current_evaluation; exact: (@hPositive y hy).
Qed.
