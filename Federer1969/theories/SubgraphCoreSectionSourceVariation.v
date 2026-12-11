(** Federer (1969), 4.5.9 (14), p. 493. The original variation
    of the Hausdorff-density representative, including for slices,
    is the Hausdorff carrier weighted by the original vector mass. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing
  AlternatingIsomorphism PairingLinear SmoothCompactSet LinearBasis
  FiniteDualDimension
  CurrentSpaces CurrentEvaluation CurrentCoefficientNorms CurrentVectorSpaces
  CurrentSupportGeometry CurrentRectifiableSourceUP CurrentCompactCovectorTest
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  CurrentCarriedAmbientDensityVariation CurrentCarriedLoneTraceRepresentation
  EuclideanRadonNormPresentation MeasurableRectifiableCarrierRadon
  RadonBorelRegularity RectifiableSetUP HausdorffMeasure
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureDensity
  RestrictedIntegralIdentity PartialZeroExtension PartialFunctionBasic
  FiniteCoordinateFieldSummable SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreSectionSourceVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N d : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation XI := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation H := (@hausdorff_measure R XI d).
Local Notation hH := (@hausdorff_measure_is_measure R XI d).
Local Notation V := (exterior_power X d).
Local Notation VN := (@current_vector_mass R h2 N d).
Local Notation hVN := (@current_vector_mass_real_norm R h2 N d).
Local Notation F := (@setT X).
Hypothesis hF : forall x, F x -> norm_domain_interior NX F x.
Local Notation C := (@current_space R h2 N F hF d).
Local Notation D := (@current_test_space R h2 N F hF d).
Local Notation cv := (@current_value R h2 N F hF d).
Local Notation tv := (@current_test_value R h2 N F hF d).
Local Notation rep := (@is_integration_representable_current R h2 N d F hF).
Local Notation gamma T hT :=
  (@CurrentOpenAmbientVariation.value R h2 N d F hF T hT).

(** Source for [subgraph_core_section_source_variation]: use the
    original all-test action from 4.3.8(2), p. 444, with 4.1.7,
    p. 358, for the mass measure in 4.5.9 (14), p. 493. Compact
    covector tests recover the finitely many scalar coordinates. *)
Lemma subgraph_core_section_source_variation (K : smooth_compact_set hNX F)
    (B : set XI) (xi : X -> V) (T : C) :
  @is_measure_m_rectifiable R XI H d B -> measure_measurable H B ->
  (forall x, ~ smooth_compact_carrier K x -> xi x = 0) ->
  measure_almost_everywhere H [set x | ~ B x -> xi x = 0] ->
  @is_current_rectifiable_source R h2 N d F hF xi T ->
  @compact XT (@current_support R h2 N F hF d T) ->
  exists hT : rep T, gamma T hT = measure_with_density (measure_restrict H B)
    (real_total_integrand (fun x => VN (xi x))).
Proof.
move=> hRect hB hOffK hOffB hAction hCompact.
pose mu := measure_restrict H B.
have hm : is_measure mu := measure_restrict_is_measure hH B.
have hAct phi : is_measure_integral mu
    (real_total_integrand (fun x => pairing (xi x) (tv phi x))) (cv T phi)%:E.
  apply: (restricted_integral_zero_extension_iff hH _ _ hB).2.
  apply: (measure_integral_almost_equal hH (hAction phi)).
  apply: (measure_almost_everywhere_mono hH _ hOffB) => x hx.
  exists (pairing (xi x) (tv phi x))%:E; split.
  - by apply/real_total_integrand_graph.
  apply/partial_function_zero_extension_graph.
  case: (pselect (B x)) => hBx.
  - left; split; first exact: hBx.
    by apply/real_total_integrand_graph.
  right; split; first exact: hBx.
  by rewrite (hx hBx) -pairing_leftE linear0.
have [k [b hb]] := @current_vector_finite_basis R h2 N d.
have hCoordinates i :
    summable_real_functions mu (fun x => dual_basis hb i (xi x)).
  pose a := hom_to_form (dual_basis hb i).
  have [phi hPhi] := @current_compact_covector_test_exists R h2 N d F hF K a.
  have ePair x : pairing (xi x) (tv phi x) = dual_basis hb i (xi x).
    have eA : pairing (xi x) a = dual_basis hb i (xi x).
      by rewrite /a /pairing hom_to_formK.
    rewrite -eA; case: (pselect (smooth_compact_carrier K x)) => hx.
    - by rewrite hPhi.
    by rewrite (hOffK x hx) -!pairing_leftE !linear0.
  have eFun : (fun x => pairing (xi x) (tv phi x)) =
      (fun x => dual_basis hb i (xi x)) := funext ePair.
  exists (cv T phi); rewrite -eFun; exact: hAct.
have [_ [a [_ hLp]]] := @finite_coordinate_field_lone R X V VN hVN
  k b hb mu hm xi hCoordinates.
have hRad := @measurable_rectifiable_carrier_radon R N d B hB hRect.
have hRadNorm := @euclidean_radon_norm_presentation R N mu hm hRad.
have hReg := @radon_borel_regular R XT mu hm hRadNorm.
have hFinite : (mu setT < +oo)%E by rewrite /mu /measure_restrict setIT;
  exact: hRect.2.
have hCarried : mu (~` F) = 0%E by rewrite setCT; exact: measure_empty hm.
have hRep := @current_carried_lone_trace_representation R h2 N d F hF
  mu hm hReg hFinite hCarried xi hLp T hAct.
have hT : rep T by do 2 eexists; exact: hRep.
exists hT.
exact: (@current_carried_ambient_density_variation R h2 N d mu hm xi hLp
  F hF hReg hFinite hCarried T hRep hT hCompact).
Qed.

End SubgraphCoreSectionSourceVariation.
