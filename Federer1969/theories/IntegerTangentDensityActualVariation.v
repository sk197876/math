(** Federer (1969), 4.1.28, p. 385:
    the final measure equality is an
    additional conclusion of the characterization.
    The density in that equality is
    the actual partial metric density of
    the original ambient variation. Its values
    off the rectifiable carrier are handled
    by the preceding density theorem, rather
    than assumed in condition (5). *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerOwnNormTopology ExteriorGrading CurrentCoefficientNorms CurrentSpaces
  CurrentIntegrationCriterion CurrentMassSealed CurrentMassRepresentation
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentCompactOpenAmbientVariation IntegerTangentAmbientMetricGeometry
  RectifiableCurrentCharacterisationUP RectifiableTangentDensityFiniteMass
  CarrierMetricDensityIdentification HausdorffMeasure MeasureUP MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureDensityUP MeasureDensity
  RadonBorelRegularity PartialFunctionUP MetricDensities SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [integer_tangent_density_actual_variation]: the
    original moreover clause of 4.1.28,
    p. 385, proved from condition (4).
    Equality holds on every ambient set;
    the original density domain is retained.
    No integer upper bound is imposed. *)
Theorem integer_tangent_density_actual_variation (R : realType)
    (h2 : (1+1 : R) != 0) n m (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU m)
    (hT : @is_integration_representable_current R h2 n m U hU T) :
  let hNX := inner_norm_real_norm (@euclidean_inner_productP R n) in
  let XT := real_norm_metric_space hNX in
  let H := @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m in
  let Gamma := @CurrentOpenAmbientVariation.value R h2 n m U hU T hT in
  @compact XT (@current_support R h2 n U hU m T) ->
  @is_integer_tangent_density_current R h2 n m U hU T ->
  Gamma = measure_with_density H (@metric_density R XT m Gamma).
Proof.
move=> hNX XT H Gamma hCompact hOriginal.
have [B [g [hB [hRect [hSupport [hLp [hField [hRep [hAmbient [hRectGamma hGeometry]]]]]]]]]] :=
  @integer_tangent_ambient_metric_geometry R h2 n m U hU T hCompact hT hOriginal.
pose HN := @hausdorff_measure R XT m.
have hPresentation : HN = H.
  apply: funext => A.
  exact: @inner_own_norm_hausdorff R (R_n R n) (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) m A.
have hGamma := @current_open_ambient_variation_measure R h2 n m U hU T hT.
have hGammaRadon := @current_compact_open_ambient_variation_radon R h2 n m U hU T hT hCompact.
have hGammaBorel := radon_borel_regular hGamma hGammaRadon.
have hMass := @rectifiable_tangent_density_finite_mass R h2 n m U hU T hOriginal.
have hFinite : (Gamma setT < +oo)%E.
  by rewrite /Gamma (@current_open_ambient_variation_total R h2 n m U hU T hT).
pose k := fun x => @current_vector_mass R h2 n m (g x).
have hNonnegative x : 0 <= k x.
  exact: real_seminorm_nonnegative (@current_vector_mass_real_norm R h2 n m).1 (g x).
have hDensity : is_measure_density (measure_restrict HN B) (real_total_integrand k) Gamma.
  rewrite hPresentation /Gamma hAmbient; exact: measure_with_density_laws.
have hOn : measure_almost_everywhere (measure_restrict HN B) [set x |
    partial_function_graph (@metric_density R XT m Gamma) x (k x)%:E].
  rewrite hPresentation.
  apply: (measure_almost_everywhere_mono
    (measure_restrict_is_measure (@hausdorff_measure_is_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) B) _ hGeometry)
      => x [q [_ [_ [hNorm [hDensityAt _]]]]].
  change (partial_function_graph (@metric_density R XT m Gamma) x (k x)%:E).
  by rewrite /k hNorm.
have hBNorm : measure_measurable HN B by rewrite hPresentation.
have hIdentity := @carrier_metric_density_identification R XT m Gamma B k
  hGamma hGammaBorel hFinite hBNorm hNonnegative hDensity hOn.
change (is_measure_density HN (@metric_density R XT m Gamma) Gamma) in hIdentity.
rewrite hPresentation in hIdentity.
apply: funext => A.
exact: (@measure_density_unique R (R_n R n) H (@metric_density R XT m Gamma)
  Gamma (measure_with_density H (@metric_density R XT m Gamma)) hIdentity
  (measure_with_density_laws H _) A).
Qed.
