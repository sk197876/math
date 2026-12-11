(** Federer (1969), 4.1.28, p. 386:
    the original ambient variation is the
    Hausdorff carrier weighted by the density's
    mass. The trace representation on U,
    exact variation law of 4.1.7 and
    Borel-hull image argument retain every
    target set and the original compact support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureIntegralUP
  Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  CurrentCoefficientNorms CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  NormalisedCurrentSealed OpenCurrentDensityUP CurrentRepresentedDensityVariation
  PartialFunctionBasic MeasureUP MeasureAlmostUP MeasureBasic MeasurePushforward
  MeasureDensity MeasureLpNorm MeasureLpMembershipUP MeasureLoneNormIntegral
  TotalVectorNormIntegrability MeasureIntegralGraphEquivalence SummableRealFunctionUP
  BorelRegularMeasureUP RadonMeasureUP RadonBorelRegularity
  OpenSubspaceMeasure SubspaceBorelRegularMeasure CurrentFiniteBorelTraceRadon
  CurrentCarriedLoneTraceRepresentation CarriedTraceDensityImage
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentCompactOpenAmbientVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section AmbientDensityVariation.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Variable gamma : set X -> \bar R.
Hypothesis hGamma : is_measure gamma.
Variable g : X -> V.
Hypothesis hLp : is_measure_lp_function gamma 1%R
  (partial_function_total (fun x => (g x : real_norm_metric_space hVN))).

(** Source for [current_total_lone_mass_summable]: the
    finite mass-norm integral of the original
    density in 4.1.28, p. 386,
    by the already proved L1 formula
    of 2.4.12, p. 86. No
    new norm or integrability convention is introduced. *)
Lemma current_total_lone_mass_summable :
  is_measure_summable gamma (real_total_integrand (fun x => VN (g x))).
Proof.
pose f := partial_function_total (fun x => (g x : real_norm_metric_space hVN)).
have hNonnegative := @measure_lp_norm_nonnegative R X V VN hVN gamma 1%R f
  hGamma hLp.1 hLp.2.1.1.
have hNumber : measure_lp_norm gamma VN 1%R f \is a fin_num.
  rewrite (ge0_fin_numE hNonnegative); exact: hLp.2.2.1.
pose b := fine (measure_lp_norm gamma VN 1%R f).
have hValue : measure_lp_norm gamma VN 1%R f = b%:E by rewrite /b fineK.
have hNorm := @measure_lone_norm_integral R X V VN hVN gamma hGamma f hLp.
rewrite hValue in hNorm.
exists b; exact: (@measure_integral_graph_equivalent R X gamma _ _ b%:E
  (@total_vector_norm_power_one_graph R X V VN hVN g) hNorm).
Qed.

Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Hypothesis hRegular : @is_borel_regular_measure R XT gamma.
Hypothesis hFinite : (gamma setT < +oo)%E.
Hypothesis hCarried : gamma (~` U) = 0%E.
Local Notation tau := (@open_subspace_measure R XT U gamma).
Local Notation xi := (fun x : UT => g (set_val x)).
Variable T : @current_space R h2 n U hU m.
Hypothesis hRep : @is_current_integration_representation R h2 n m U hU T tau xi.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.

(** Source for [current_carried_ambient_density_variation]: the
    first displayed measure equality in the
    implication (4) to (5) of
    4.1.28, p. 386, before replacing
    mass by Euclidean length on simple vectors.
    The original compact support supplies Radon
    regularity of the actual ambient variation;
    equality holds on every original target set. *)
Theorem current_carried_ambient_density_variation :
  @compact XT (@current_support R h2 n U hU m T) ->
  @CurrentOpenAmbientVariation.value R h2 n m U hU T hT =
    measure_with_density gamma (real_total_integrand (fun x => VN (g x))).
Proof.
move=> hCompact.
have hTau : is_measure tau := @subspace_image_measure_laws R XT U gamma hGamma.
have hTauRadon := @current_finite_borel_trace_radon R n U hU gamma hGamma hRegular hFinite.
have hField := @current_carried_lone_trace_field R h2 n m U hU gamma
  hGamma hRegular hFinite hCarried g hLp.
have hVariation := @current_represented_original_variation R h2 n m U hU
  tau hTau hTauRadon xi hField T hRep hT.
have hAmbientImage := esym (@current_open_ambient_variation_actual R h2 n m U hU T hT).
rewrite hVariation in hAmbientImage.
have hAmbientMeasure := @current_open_ambient_variation_measure R h2 n m U hU T hT.
have hAmbientRadon := @current_compact_open_ambient_variation_radon R h2 n m U hU T hT hCompact.
have hImageRegular : is_borel_regular_measure (measure_pushforward (@set_val XT U)
    (measure_with_density tau (real_total_integrand (fun x : UT => VN (xi x))))).
  rewrite hAmbientImage; exact: radon_borel_regular hAmbientMeasure hAmbientRadon.
have hPush : measure_pushforward (@set_val XT U) tau = gamma.
  exact: (@current_carried_lone_trace_pushforward R n U gamma hGamma hCarried).
have hImage := @carried_trace_density_image R XT U gamma hGamma hRegular hFinite hPush
  (fun x => VN (g x)) (fun x => real_seminorm_nonnegative hVN.1 (g x))
  current_total_lone_mass_summable hImageRegular.
exact: eq_trans (esym hAmbientImage) hImage.
Qed.
End AmbientDensityVariation.
