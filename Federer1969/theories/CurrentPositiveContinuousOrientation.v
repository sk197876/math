(** Federer (1969), 4.1.31, p. 390:
    for a positive multiple of a
    continuous unit relative density, the
    ACTUAL original normalized orientation equals
    that field at every carrier point.
    The geometric local patch supplies positive
    finite Hausdorff ball masses separately. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  MetricSubsetBackground InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentOrientationSealed
  OpenCurrentDensityUP DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP
  CurrentRepresentedDensityVariation CurrentPositiveUnitRepresentation
  CurrentRelativeContinuousOrientation MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureDensity MeasureDensityNullSets RadonMeasureUP RadonBorelRegularity
  BorelRegularMeasureUP TopologicalBorel MetricClosedBalls
  PartialFunctionUP SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_positive_continuous_relative_orientation]:
    apply the original normalized-density
    reconstruction, the exact variation,
    and the continuous relative ball mean
    to the local r zeta model
    in 4.1.31, p. 390.
    No total extension defines the original
    partial orientation outside its domain. *)
Theorem current_positive_continuous_relative_orientation
    (R : realType) (h2 : (1 + 1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (gamma : set (current_domain R n U) -> \bar R)
    (g : current_domain R n U -> exterior_power (R_n R n) m)
    (c : R) (hC : 0 < c)
    (T : @current_space R h2 n U hU m)
    (hRep : @is_current_integration_representation R h2 n m U hU
      T gamma (fun x => c*:g x))
    (hUnit : measure_almost_everywhere gamma
      [set x | @current_vector_mass R h2 n m (g x) = 1])
    (hT : @is_integration_representable_current R h2 n m U hU T)
    (Q : set (R_n R n))
    (eta : metric_subset (Q : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (hEta : continuous eta)
    (hCarrier : measure_almost_everywhere gamma [set z |
      exists q : metric_subset (Q : set (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n)))),
        set_val q = set_val z /\ g z = eta q])
    (b : metric_subset (Q : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))))
    (bU : metric_subset (U : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))))) (hSame : set_val b = set_val bU) (cap : R) :
  0 < cap ->
  (forall r : R, 0 < r -> r < cap -> exists mass : R,
    gamma (metric_closed_ball bU r) = mass%:E /\ 0 < mass) ->
  partial_function_graph (@CurrentOrientation.value R h2 n m U hU T hT)
    bU (eta b).
Proof.
move=> hCap hFinite.
pose UT := [the metricType R of metric_subset (U : set (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))))].
pose V := exterior_power (R_n R n) m.
pose VN := @current_vector_mass R h2 n m.
pose mu := @NormalisedCurrent.measure R h2 n m U hU T hT.
pose xi := @NormalisedCurrent.auxiliary_density R h2 n m U hU T hT.
have hGamma := distribution_representation_measure hRep.
have hRadon := distribution_representation_radon hRep.
have hField : @is_locally_integrable_open_current_density R h2 n m U gamma
    (fun x => c*:g x).
  exact: conj (distribution_representation_weak_measurable hRep)
    (distribution_representation_compact_norm hRep).
have hVariation := @current_represented_original_variation R h2 n m U hU
  gamma hGamma hRadon (fun x => c*:g x) hField T hRep hT.
have hAgreement := @current_positive_unit_density_agreement R h2 n m U hU
  gamma g c hC T hRep hUnit hT.
have hCarried : measure_almost_everywhere mu [set z |
    exists q : metric_subset (Q : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))),
      set_val q = set_val z /\ g z = eta q].
  rewrite /mu hVariation.
  exact: (@measure_density_almost_everywhere R UT gamma _ hGamma
    (real_total_integrand (fun x => VN (c*:g x))) _
    (measure_with_density_laws gamma _) hCarrier).
have hMu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU T hT)).
have hDensity : measure_almost_everywhere mu [set z |
    exists q : metric_subset (Q : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))),
      set_val q = set_val z /\ xi z = eta q].
  apply: (@measure_almost_everywhere_mono R UT mu hMu _ _ _
    (measure_almost_everywhere_and hMu hAgreement hCarried))=> z [hXi [q [hPoint hG]]].
  exists q; split; first exact hPoint.
  exact: eq_trans hXi hG.
have hSmallMass r (hR : 0 < r) (hSmall : r < cap) :
    exists mass : R, mu (metric_closed_ball bU r) = mass%:E /\ 0 < mass.
  have [mass [hMass hPositive]] := hFinite r hR hSmall.
  have hMeas := @borel_regular_borel_measurable R UT gamma hGamma
    (radon_borel_regular hGamma hRadon) (metric_closed_ball bU r)
    (closed_borel_set (@metric_closed_ball_closed R UT bU r)).
  exists (c * mass); split; last exact: mulr_gt0 hC hPositive.
  exact: (@current_positive_unit_finite_set_mass R h2 n m U hU gamma g c hC
    T hRep hUnit hT (metric_closed_ball bU r) mass hMeas hMass).
exact: (@current_relative_continuous_orientation_at_point R h2 n m U hU T hT
  Q eta hEta hDensity b bU hSame cap hCap hSmallMass).
Qed.
