(** Federer (1969), 4.1.28, p. 386:
    the exact integral of each density
    length is the original current mass.
    The original representation is taken on
    U and its trace is transported
    back to the given finite carrier.
    No compactness of the current support
    is needed in this trace argument. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  CurrentMassRepresentation CurrentCarriedLoneTraceRepresentation
  CurrentRepresentedDensityVariation CurrentCarriedAmbientDensityVariation
  OpenCurrentDensityUP DistributionIntegrationRepresentationUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  PartialZeroExtensionLaws MeasureUP MeasurePushforward MeasureDensity
  MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureLpMembershipUP SummableRealFunctionUP RadonMeasureUP
  BorelRegularMeasureUP OpenSubspaceMeasure SubspaceBorelRegularMeasure
  CurrentFiniteBorelTraceRadon InjectivePushforwardIntegral CovariantMeasureImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section TraceMass.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation UT := (current_domain R n U).
Variable gamma : set X -> \bar R.
Hypothesis hGamma : is_measure gamma.
Hypothesis hRegular : @is_borel_regular_measure R XT gamma.
Hypothesis hFinite : (gamma setT < +oo)%E.
Hypothesis hCarried : gamma (~` U) = 0%E.
Variable g : X -> V.
Hypothesis hLp : is_measure_lp_function gamma 1%R
  (partial_function_total (fun x => (g x : real_norm_metric_space hVN))).
Local Notation tau := (@open_subspace_measure R XT U gamma).
Local Notation xi := (fun x : UT => g (set_val x)).
Variable T : @current_space R h2 n U hU m.
Hypothesis hRep : @is_current_integration_representation R h2 n m U hU T tau xi.

(** Source for [current_carried_lone_trace_mass]: the
    equality integral |η_j| = M(T_j)
    used before the countable carrier union
    in 4.1.28, p. 386. It
    holds for arbitrary original trace representations,
    with no ambient-image Radon or compact-support premise. *)
Theorem current_carried_lone_trace_mass :
  is_measure_integral gamma (real_total_integrand (fun x => VN (g x)))
    (@CurrentMass.value R h2 n m U hU T).
Proof.
have hTau : is_measure tau := @subspace_image_measure_laws R XT U gamma hGamma.
have hTauRadon := @current_finite_borel_trace_radon R n U hU gamma
  hGamma hRegular hFinite.
have hField := @current_carried_lone_trace_field R h2 n m U hU gamma
  hGamma hRegular hFinite hCarried g hLp.
have hT : @is_integration_representable_current R h2 n m U hU T.
  by exists tau,xi.
have hVariation := @current_represented_original_variation R h2 n m U hU
  tau hTau hTauRadon xi hField T hRep hT.
have [b hNorm] := @current_total_lone_mass_summable R h2 n m gamma hGamma g hLp.
have hPush := @current_carried_lone_trace_pushforward R n U gamma hGamma hCarried.
have hImage : is_measure_integral (measure_pushforward (@set_val XT U) tau)
    (real_total_integrand (fun x => VN (g x))) b%:E.
  by rewrite hPush.
have hInclusion : injective (@set_val XT U) by move=> x y h; exact: val_inj h.
have hPull := (@injective_pushforward_integral_iff R UT XT tau hTau
  (@set_val XT U) (real_total_integrand (fun x => VN (g x))) hInclusion b%:E).2 hImage.
have hTrace : is_measure_integral tau
    (real_total_integrand (fun x : UT => VN (xi x))) b%:E.
  apply: (measure_integral_graph_equivalent _ hPull) => x a.
  by rewrite precompose_total_integrand_graph real_total_integrand_graph.
have hWhole : is_measure_subset_integral tau setT
    (real_total_integrand (fun x : UT => VN (xi x))) b%:E.
  apply: (measure_integral_graph_equivalent _ hTrace) => x a.
  exact: iff_sym (partial_zero_extension_whole_graph _ _ x a).
have hMass : @CurrentMass.value R h2 n m U hU T = b%:E.
  rewrite (@current_represented_mass_total R h2 n m U hU T hT) hVariation
    (measure_with_density_laws tau _ setT).
  exact: measure_upper_integral_unique (measure_upper_integral_specification _ _) hWhole.2.1.
by rewrite hMass.
Qed.
End TraceMass.
