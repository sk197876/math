(** Federer (1969), 4.1.31, p. 390:
    a positive local multiplicity leaves
    the normalized orienting vector unchanged.
    Use the original exact variation and
    the already proved unit-density reconstruction,
    before passing to the actual ball limit. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology MeasureIntegralBounds
  ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed OpenCurrentDensityUP
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CurrentRepresentedUnitDensity CurrentRepresentedDensityVariation
  PartialFunctionBasic PartialZeroExtension SummableRealFunctionUP
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureDensityUP MeasureDensity MeasureDensityNullSets MeasureDensityTransfer
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralAlmostEquality
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence RestrictedIntegralIdentity FiniteMeasureBoundedNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PositiveUnitRepresentation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation UT := (current_domain R n U).
Variable gamma : set UT -> \bar R.
Variable g : UT -> V.
Variable c : R.
Hypothesis hC : 0 < c.
Variable T : @current_space R h2 n U hU m.
Hypothesis hRep : @is_current_integration_representation R h2 n m U hU
  T gamma (fun x => c*:g x).
Hypothesis hUnit : measure_almost_everywhere gamma [set x | VN (g x) = 1].
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Let hGamma := distribution_representation_measure hRep.
Let hRadon := distribution_representation_radon hRep.
Let hField : @is_locally_integrable_open_current_density R h2 n m U gamma
    (fun x => c*:g x) :=
  conj (distribution_representation_weak_measurable hRep)
    (distribution_representation_compact_norm hRep).
Local Notation H := (real_total_integrand (fun x : UT => VN (c*:g x))).

(** Source for [current_positive_unit_density_agreement]:
    the original normalized density equals
    the unit local orientation almost
    everywhere for the ACTUAL variation,
    by 4.1.7, pp. 357–358.
    Positive multiplicity is canceled only
    after the old reconstruction theorem. *)
Theorem current_positive_unit_density_agreement :
  measure_almost_everywhere mu [set x | xi x = g x].
Proof.
have hVariation := @current_represented_original_variation R h2 n m U hU
  gamma hGamma hRadon (fun x => c*:g x) hField T hRep hT.
have [w [_ [_ [_ [hReconstruct hAgree]]]]] :=
  @current_represented_unit_density R h2 n m U hU gamma hGamma hRadon
    (fun x => c*:g x) hField T hRep hT.
have hUnitMu : measure_almost_everywhere mu [set x | VN (g x) = 1].
  rewrite hVariation.
  exact: (@measure_density_almost_everywhere R UT gamma
    (measure_with_density gamma H) hGamma H _
    (measure_with_density_laws gamma H) hUnit).
have hMu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU T hT)).
have hAgreeMu : measure_almost_everywhere mu [set x | w x = xi x].
  by rewrite hVariation.
apply: (@measure_almost_everywhere_mono R UT mu hMu _ _ _
  (measure_almost_everywhere_and hMu hUnitMu hAgreeMu))=> x [hNorm hSame].
have hReconstruction := hReconstruct x.
rewrite (real_seminorm_scale hVN.1) (ger0_norm (ltW hC)) hNorm mulr1 in hReconstruction.
apply: (scalerI (lt0r_neq0 hC)).
rewrite -hSame; exact hReconstruction.
Qed.

(** Source for [current_positive_unit_finite_set_mass]:
    on each measurable finite carrier
    subset, the actual variation is
    exactly c times Hausdorff measure.
    This gives positive finite original
    small balls at every manifold point,
    as used in 4.1.31, p. 390. *)
Theorem current_positive_unit_finite_set_mass (A : set UT) (mass : R) :
  measure_measurable gamma A -> gamma A = mass%:E ->
  mu A = (c * mass)%:E.
Proof.
move=> hA hMass.
pose nu := measure_restrict gamma A.
have hNu := measure_restrict_is_measure hGamma A.
have hTotal : nu setT = mass%:E.
  by rewrite /nu /measure_restrict setIT hMass.
have hRestricted := @finite_measure_constant_integral R UT nu hNu mass c hTotal.
have hFiniteConstant : is_measure_integral nu (real_total_integrand (fun _ : UT => c)) (c*mass)%:E.
  apply: (@measure_integral_graph_equivalent R UT nu _ _ _ _ hRestricted)=>x y.
  exact: iff_sym (real_total_integrand_graph (fun _:UT=>c) x y).
have hConstant := (@restricted_integral_zero_extension_iff R UT gamma hGamma A
  (real_total_integrand (fun _ : UT => c)) (c * mass)%:E hA).1 hFiniteConstant.
have hAlmost : measure_almost_equal gamma
    (real_total_integrand (fun _ : UT => c)) H.
  apply: (@measure_almost_everywhere_mono R UT gamma hGamma _ _ _ hUnit)=> x hx.
  exists c%:E; split; rewrite real_total_integrand_graph; first reflexivity.
  by rewrite (real_seminorm_scale hVN.1) (ger0_norm (ltW hC)) hx mulr1.
have hCut := @zero_extension_almost_equal R UT (extended_real_line R) gamma hGamma
  0%E A _ _ hAlmost.
have hActual := measure_integral_almost_equal hGamma hConstant hCut.
have hVariation := @current_represented_original_variation R h2 n m U hU
  gamma hGamma hRadon (fun x => c*:g x) hField T hRep hT.
rewrite hVariation (measure_with_density_laws gamma H A) /measure_subset_upper_integral.
exact: (measure_upper_integral_unique
  (measure_upper_integral_specification gamma _) hActual.2.1).
Qed.
End PositiveUnitRepresentation.
