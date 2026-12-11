(** Federer (1969), 4.1.28, p. 386. For a simple density of
    Euclidean length one, the original current variation on every
    ambient set is Hausdorff measure restricted to its carrier.
    Restriction to one univalent chart therefore loses exactly the
    Hausdorff measure outside the chart. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearMaps ExteriorGrading ExteriorNorm AlternatingForms AlternatingPairing
  AssociatedSubspace CurrentDomain CurrentSpaces CurrentCoefficientNorms
  CurrentSimpleVectorEuclideanNorm CurrentSupportGeometry CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP CurrentMassSealed CurrentMeasurableRestriction
  CurrentOpenAmbientVariationUP CurrentOpenAmbientVariationSealed
  CurrentCarriedAmbientDensityVariation RectifiableCarrierPartialDensityVariation
  CurrentChartRestrictionResidual RectifiableLargeUnivalentChart
  MeasurableRectifiableCarrierRadon EuclideanRadonNormPresentation
  MeasureUP MeasureRestriction MeasureRestrictionSupport MeasureLpMembershipUP
  MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic MeasureDensityUP MeasureDensity
  MeasureDensityTransfer CharacteristicFunctionUP RegularCharacteristicDensity
  SummableRealFunctionUP RadonBorelRegularity BorelRegularMeasureUP
  PartialFunctionUP PartialFunctionSourcePostcomposition ExtendedRealOrderTopology
  RectifiableSetUP HausdorffMeasure MetricLipschitzCompactImage LipschitzUP LipschitzBasic
  TopologicalBorel ContinuousBorelPreimages IsotropyGroupTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section UnitDensity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation D := (R_n R m).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation DT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R m))).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation EN := (exterior_norm (euclidean_two_nonzero R)
  (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation UT := (current_domain R n U).
Variable T : @current_space R h2 n U hU m.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Hypothesis hCompact : @compact XT (@current_support R h2 n U hU m T).
Local Notation Gamma := (@CurrentOpenAmbientVariation.value R h2 n m U hU T hT).
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Variable B : set X.
Hypothesis hB : measure_measurable H B.
Hypothesis hRect : @is_measure_m_rectifiable R IT H m B.
Hypothesis hBU : B `<=` U.
Local Notation gamma := (measure_restrict H B).
Variable eta : partial_function X (real_norm_metric_space hVN).
Hypothesis hLp : is_measure_lp_function gamma 1%R eta.
Hypothesis hAction : forall phi : @current_test_space R h2 n U hU m,
  is_measure_integral gamma (partial_function_source_postcompose eta
    (fun x v => ((pairing v (@current_test_value R h2 n U hU m phi x))%:E
      : extended_real_line R))) (@current_value R h2 n U hU m T phi)%:E.
Hypothesis hUnit : measure_almost_everywhere gamma [set x | exists v : V,
  partial_function_graph eta x v /\ simple v /\ EN v = 1].

(** Source for [rectifiable_unit_carrier_variation]: the unit-density
    special case preceding the mass error display in 4.1.28, p. 386.
    The field may have exceptional or undefined original values. *)
Theorem rectifiable_unit_carrier_variation : Gamma = gamma.
Proof.
have hH := @hausdorff_measure_is_measure R IT m.
have hG := measure_restrict_is_measure hH B.
have hRadon := @measurable_rectifiable_carrier_radon R n m B hB hRect.
have hRegular := @radon_borel_regular R XT gamma hG
  (@euclidean_radon_norm_presentation R n gamma hG hRadon).
have hFinite : (gamma setT < +oo)%E.
  by rewrite /measure_restrict setIT; exact: hRect.2.
have hCarried : gamma (~` U) = 0%E.
  exact (@measure_restrict_outside_null R _ _ hH B (~` U)
    (fun x hOutside hInside => hOutside (@hBU x hInside))).
have [g [hExt [hGLp [_ [hRep _]]]]] :=
  @rectifiable_carrier_partial_density_variation R h2 n m U hU B hB hRect hBU
    eta T hLp hAction.
have hOriginal := @current_carried_ambient_density_variation R h2 n m gamma hG
  g hGLp U hU hRegular hFinite hCarried T hRep hT hCompact.
pose k := real_total_integrand (fun x : X => VN (g x)).
pose one := real_total_integrand (fun _ : X => (1:R)).
have hEq : measure_almost_equal gamma k one.
  apply: (measure_almost_everywhere_mono hG _ hUnit) => x [v [hv [hs hu]]].
  exists (1:R)%:E; split; rewrite real_total_integrand_graph //.
  by rewrite (hExt x v hv) (@current_simple_vector_euclidean_norm R h2 n m v
    (fun _ => hs)) (bool_irrelevance h2 (euclidean_two_nonzero R)) hu.
have hChi : is_characteristic_function (setT : set X) (fun _ => (1:R)).
  constructor; first by [].
  by move=> x h; case: (h Logic.I).
have hDensity := @measure_density_almost_equal R X gamma (measure_with_density gamma k)
  hG k one (measure_with_density_laws gamma k) hEq.
have hOne := @regular_characteristic_density R X gamma hG
  (@borel_regular_is_regular R XT gamma hG hRegular) setT (fun _ => (1:R)) hChi.
apply: funext => A; rewrite hOriginal.
have h := @measure_density_unique R X gamma one (measure_with_density gamma k)
  (measure_restrict gamma setT) hDensity hOne A.
by rewrite /measure_restrict setTI in h.
Qed.

(** Source for [rectifiable_large_chart_residual_mass]: Federer
    4.1.28, p. 386. The chart is univalent on a compact subset of
    the original positive-dimensional source. The original mass of
    the difference equals the discarded Hausdorff measure, which is
    strictly smaller than the prescribed epsilon. *)
Theorem rectifiable_large_chart_residual_mass (epsilon : R) :
  (0 < m)%N -> 0 < epsilon ->
  exists (C : set D) (f : D -> X),
    @compact DT C /\ @is_metric_lipschitz R DT XT setT f /\
    (forall x y, C x -> C y -> f x = f y -> x = y) /\
    f @` C `<=` B /\
    exists hA : measure_measurable mu ((@set_val XT U) @^-1` (f @` C)),
      @CurrentMass.value R h2 n m U hU
        (T - @current_measurable_restriction R h2 n m U hU T hT
          ((@set_val XT U) @^-1` (f @` C)) hA) = H (B `\` (f @` C)) /\
      (H (B `\` (f @` C)) < epsilon%:E)%E.
Proof.
move=> hm he.
have [C [f [hc [hf [hi [hCB hError]]]]]] :=
  @rectifiable_large_univalent_chart R m n B epsilon hm hRect hB he.
have [L [hL hBound]] := hf.
have hfC : @is_metric_lipschitz R DT XT C f.
  exists L; split; first exact: hL.
  exact: (@metric_lipschitz_bound_restrict R DT XT setT C f L
    (fun _ _ => Logic.I) hBound).
have hClosed := compact_closed (@metric_hausdorff R XT)
  (@metric_lipschitz_compact_image R DT XT C f hc hfC).
have hPre := @continuous_borel_preimage UT XT (@set_val XT U)
  (@set_type_val_continuous XT U) (f @` C) (closed_borel_set hClosed).
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
have hMeasure := distribution_representation_measure hBase.
have hA := @borel_regular_borel_measurable R UT mu hMeasure
  (@radon_borel_regular R UT mu hMeasure (distribution_representation_radon hBase))
  ((@set_val XT U) @^-1` (f @` C)) hPre.
exists C, f; split; first exact: hc.
split; first exact: hf.
split; first exact: hi.
split; first exact: hCB.
exists hA; split; last exact: hError.
rewrite (@current_chart_restriction_residual_mass R h2 n m U hU T hT _ hA).
have h := @CurrentOpenAmbientVariation.laws R h2 n m U hU T hT (~` (f @` C)).
rewrite rectifiable_unit_carrier_variation in h.
exact: esym h.
Qed.
End UnitDensity.
