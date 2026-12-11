(** Federer (1969), 4.1.28, p. 386:
    the original orienting field equals eta/|eta|
    almost everywhere for the original Hausdorff
    carrier. Reuse the actual orientation and
    normalized-density uniqueness from 4.1.7,
    pp. 357–358. The integer multiplicity
    gives the lower bound needed to transfer
    the variation-null exception to the carrier. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentOrientationSealed CurrentOrientationAlmost OpenCurrentDensityUP
  CurrentRepresentedDensityVariation CurrentRepresentedUnitDensity
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureDensity FinitePositiveDensityLower
  RadonMeasureUP PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section DensityOrientationLowerBound.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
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
Hypothesis hGamma : is_measure gamma.
Hypothesis hRadon : is_radon_measure gamma.
Variable xi : UT -> V.
Hypothesis hField : @is_locally_integrable_open_current_density R h2 n m U gamma xi.
Variable T : @current_space R h2 n U hU m.
Hypothesis hRep : @is_current_integration_representation R h2 n m U hU T gamma xi.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation O := (@CurrentOrientation.value R h2 n m U hU T hT).
Local Notation lambda := (measure_with_density gamma
  (real_total_integrand (fun x => VN (xi x)))).

(** Source for [current_density_lower_bound_original_orientation]:
    the last formula in the implication
    (4) to (5) of 4.1.28,
    p. 386. The density lower bound
    is an intermediate consequence of its
    positive integer length, not an additional
    premise in the original characterization. *)
Theorem current_density_lower_bound_original_orientation :
  measure_almost_everywhere gamma [set x | 1 <= VN (xi x)] ->
  measure_almost_everywhere gamma [set x |
    partial_function_graph O x ((VN (xi x))^-1 *: xi x)].
Proof.
move=> hLower.
have hVariation := @current_represented_original_variation R h2 n m U hU
  gamma hGamma hRadon xi hField T hRep hT.
have hNormal := @NormalisedCurrent.laws R h2 n m U hU T hT.
have hBase := normalised_distribution_representation_laws hNormal.
have hLambda := distribution_representation_measure hBase.
rewrite hVariation in hLambda.
have [w [_ [_ [_ [hReconstruct hAgreement]]]]] :=
  @current_represented_unit_density R h2 n m U hU gamma hGamma hRadon
    xi hField T hRep hT.
have hOrientation := @current_orientation_normalised_agreement R h2 n m U hU T hT.
rewrite hVariation in hOrientation.
pose P := [set x : UT | partial_function_graph O x (w x)].
have hLambdaP : measure_almost_everywhere lambda P.
  apply: (@measure_almost_everywhere_mono R UT lambda hLambda _ _ _
    (measure_almost_everywhere_and hLambda hAgreement hOrientation)) => x [hEq hGraph].
  change (partial_function_graph O x (w x)).
  by rewrite hEq.
have hScaledLower : measure_almost_everywhere gamma [set x | 1 <= 1*VN (xi x)].
  apply: (@measure_almost_everywhere_mono R UT gamma hGamma _ _ _ hLower)
    => x hx.
  change (1 <= 1 * VN (xi x)); by rewrite mul1r.
have hComparison := @finite_positive_density_lower R UT gamma lambda hGamma
  (fun x => VN (xi x)) (measure_with_density_laws gamma _)
  (fun x => real_seminorm_nonnegative hVN.1 (xi x)) 1%R (@ltr01 R)
  hScaledLower (~` P).
have hGammaP : measure_almost_everywhere gamma P.
  change (gamma (~` P) = 0%E).
  change (lambda (~` P) = 0%E) in hLambdaP.
  rewrite mul1e hLambdaP in hComparison.
  apply/eqP; by rewrite eq_le hComparison (measure_nonnegative hGamma).
apply: (@measure_almost_everywhere_mono R UT gamma hGamma _ _ _
  (measure_almost_everywhere_and hGamma hGammaP hLower)) => x [hGraph hAtLower].
have hPositive : 0 < VN (xi x) := lt_le_trans (@ltr01 R) hAtLower.
have hNonzero := lt0r_neq0 hPositive.
have hScale := congr1 (fun v : V => (VN (xi x))^-1 *: v) (hReconstruct x).
change ((VN (xi x))^-1 *: (VN (xi x) *: w x) = (VN (xi x))^-1 *: xi x) in hScale.
rewrite scalerA (mulVf hNonzero) scale1r in hScale.
change (partial_function_graph O x ((VN (xi x))^-1 *: xi x)).
by rewrite -hScale.
Qed.
End DensityOrientationLowerBound.
