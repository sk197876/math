(** Federer (1969), 4.1.31(2), p. 390:
    compare the masses of two densities
    for one actual finite local current.
    The original variation identity of
    4.1.7, p. 358, gives equal
    nonnegative density measures. Finite
    ordered-subset integral uniqueness then
    identifies the two scalar norms.
    No boundedness of the vector fields
    is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion OpenCurrentDensityUP CurrentDensityNormMeasurable
  CurrentRepresentedDensityVariation CurrentMassSealed CurrentMassRepresentation
  NormalisedCurrentSealed DistributionIntegrationRepresentationUP
  MeasureUP MeasureAlmostUP MeasureDensity SummableRealFunctionUP
  FiniteNonnegativeDensityUniqueness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_represented_norm_density_almost_unique]:
    the local integer-multiplicity argument in
    4.1.31(2), p. 390, compares only
    scalar mass densities. The two original
    all-test representations supply every measure,
    Radon and local-integrability law used
    here. Finite mass is needed only
    for this auxiliary local current. *)
Theorem current_represented_norm_density_almost_unique
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (mu : set (current_domain R n U)->\bar R)
    (a b : current_domain R n U->exterior_power (R_n R n) m)
    (T : @current_space R h2 n U hU m) :
  @is_current_integration_representation R h2 n m U hU T mu a ->
  @is_current_integration_representation R h2 n m U hU T mu b ->
  (@CurrentMass.value R h2 n m U hU T< +oo)%E ->
  measure_almost_everywhere mu [set x |
    @current_vector_mass R h2 n m (a x)=
      @current_vector_mass R h2 n m (b x)].
Proof.
move=> hA hB hMass.
pose UT := current_domain R n U.
pose VN := @current_vector_mass R h2 n m.
have hMu := distribution_representation_measure hA.
have hRadon := distribution_representation_radon hA.
have hFieldA : @is_locally_integrable_open_current_density R h2 n m U mu a.
  split.
  - exact: distribution_representation_weak_measurable hA.
  - exact: distribution_representation_compact_norm hA.
have hFieldB : @is_locally_integrable_open_current_density R h2 n m U mu b.
  split.
  - exact: distribution_representation_weak_measurable hB.
  - exact: distribution_representation_compact_norm hB.
have hT : @is_integration_representable_current R h2 n m U hU T.
  exists mu,a; exact: hA.
have hVariationA := @current_represented_original_variation
  R h2 n m U hU mu hMu hRadon a hFieldA T hA hT.
have hVariationB := @current_represented_original_variation
  R h2 n m U hU mu hMu hRadon b hFieldB T hB hT.
have hEqual : measure_with_density mu (real_total_integrand (fun x=>VN (a x)))=
    measure_with_density mu (real_total_integrand (fun x=>VN (b x))).
  exact: eq_trans (esym hVariationA) hVariationB.
have hFinite : (measure_with_density mu
    (real_total_integrand (fun x=>VN (a x))) setT< +oo)%E.
  rewrite -hVariationA -(@current_represented_mass_total R h2 n m U hU T hT).
  exact: hMass.
have hMeasA := @current_density_mass_measurable R h2 n m UT mu hMu a hFieldA.1.
have hMeasB := @current_density_mass_measurable R h2 n m UT mu hMu b hFieldB.1.
exact: (@finite_nonnegative_density_almost_unique R UT mu hMu
  (fun x=>VN (a x)) (fun x=>VN (b x))
  (fun x=>real_seminorm_nonnegative (@current_vector_mass_real_norm R h2 n m).1 (a x))
  (fun x=>real_seminorm_nonnegative (@current_vector_mass_real_norm R h2 n m).1 (b x))
  hMeasA hMeasB hFinite hEqual).
Qed.
