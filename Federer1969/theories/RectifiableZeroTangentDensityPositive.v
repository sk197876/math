(** Federer (1969), 4.1.28(4), p. 385:
    degree-zero consequence of the printed literal
    simplicity requirement. By 1.6.1, p. 23,
    the only simple zero-vector is the exterior
    unit. Hence condition (4) gives nonnegative
    action on nonnegative scalar tests. This is
    a supporting check of the degree-zero endpoint,
    not a positivity hypothesis on currents. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric ExteriorGrading ExteriorPowers AlternatingForms AlternatingZero
  AlternatingPairing SimpleZeroDegree CurrentSpaces CurrentDiracDensity
  CurrentCoefficientNorms RectifiableCurrentCharacterisationUP
  PartialFunctionUP PartialFunctionSourcePostcomposition PartialExtendedOrderLoci
  ExteriorNorm AssociatedSubspace MeasureApproximateTangentUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction HausdorffMeasure
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureNonnegativeLowerIntegral ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section ZeroDensityPositivity.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation H := (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R n)) 0%N).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation C := (@current_space R h2 n U hU 0%N).
Local Notation DT := (@current_test_space R h2 n U hU 0%N).
Local Notation ev := (@current_test_value R h2 n U hU 0%N).
Local Notation action := (@current_value R h2 n U hU 0%N).

(** Source for [rectifiable_zero_tangent_density_positive_action]:
    the literal degree-zero content of the
    simplicity clause in 4.1.28(4), p. 385.
    Pair the exterior unit with the scalar test,
    and apply the previously proved nonnegative
    integral bound of 2.4.4, p. 83. *)
Theorem rectifiable_zero_tangent_density_positive_action (T : C) (phi : DT) :
  @is_integer_tangent_density_current R h2 n 0%N U hU T ->
  (forall x, (0 <= zero_form_value (ev phi x))%R) ->
  (0 <= action T phi)%R.
Proof.
move=> [B [_ [_ [_ [eta [_ [hAction hGeometry]]]]]]] hPhi.
pose gamma := measure_restrict H B.
have hGamma : is_measure gamma :=
  measure_restrict_is_measure (@hausdorff_measure_is_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) 0%N) B.
have hOriginal : measure_almost_everywhere gamma [set x |
    exists v, exists q : nat, partial_function_graph eta x v /\
      simple v /\ (0 < q)%N /\
      @exterior_norm R h2 X (@euclidean_inner_product R n)
        (@euclidean_inner_productP R n) 0%N v = q%:R /\
      measure_approximate_tangent_cone
        (inner_norm_real_norm (@euclidean_inner_productP R n)) gamma 0%N x =
        [set z | FedererSimple.T v z]].
  rewrite /gamma /measure_almost_everywhere /measure_restrict -setDE.
  exact: hGeometry.
have hGood : measure_almost_everywhere gamma [set x |
    exists v, partial_function_graph eta x v /\ simple v].
  apply: (@measure_almost_everywhere_mono R X gamma hGamma _ _ _
    hOriginal).
  move=> x [v [q [hV [hSimple _]]]]; exists v; by split.
have hPositive : measure_almost_everywhere gamma
    (partial_extended_nonnegative_locus
      (partial_function_source_postcompose eta
        (fun x v => ((pairing v (ev phi x))%:E : extended_real_line R)))).
  apply: (@measure_almost_everywhere_mono R X gamma hGamma _ _ _ hGood)
    => x [v [hV hSimple]].
  exists (pairing v (ev phi x))%:E; split; first by exists v; split.
  have hUnit := (simple_zero_iff v).1 hSimple.
  rewrite lee_fin hUnit.
  change (0 <= pairing (@current_scalar_multivector_unit R n) (ev phi x))%R.
  rewrite current_scalar_multivector_unit_pairing; exact: hPhi.
have hNonnegative := @measure_lower_integral_nonnegative R X gamma hGamma _ hPositive.
have hIntegral := hAction phi.
rewrite (@measure_lower_integral_unique R X gamma _ _ _
  (measure_lower_integral_specification gamma _) hIntegral.2.2) in hNonnegative.
by move: hNonnegative; rewrite lee_fin.
Qed.
End ZeroDensityPositivity.
