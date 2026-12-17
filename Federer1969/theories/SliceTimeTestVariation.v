(** Federer (1969), 4.3.9 (2)–(3), pp. 445–446: bounds on the
    integrand of each projected test give bounds on the variation
    evaluated on positive compact scalar tests and on mass. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP RealFunctionalNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing
  CurrentSpaces CurrentDomain CurrentCoefficientNorms CurrentDualNorm
  CurrentMassSealed CurrentMassUP CurrentGlobalComassBound ExtendedSupremumUP
  CurrentIntegrationCriterion
  NormalisedCurrentSealed DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP DistributionVariationDomain
  DistributionVariationUP DistributionVariationBasic DistributionFiniteGaugeBound
  MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison MeasureIntegralUniqueness
  SummableRealFunctionUP PartialExtendedOrderLoci SmoothTestSpaces SmoothTestEvaluation
  FunctionLatticeUP CompactSupportFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTimeTestVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N p : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R N U).
Local Notation C := (@current_space R h2 N U hU p).
Local Notation D := (@current_test_space R h2 N U hU p).
Local Notation val := (@current_value R h2 N U hU p).
Local Notation tv := (@current_test_value R h2 N U hU p).
Local Notation CN := (@current_form_comass R h2 N p).
Local Notation hCN := (@current_form_comass_real_norm R h2 N p).
Local Notation WN := (@current_vector_mass R h2 N p).
Local Notation hWN := (@current_vector_mass_real_norm R h2 N p).
Local Notation rep S := (@is_integration_representable_current R h2 N p U hU S).
Local Notation variation S hS := (@NormalisedCurrent.measure R h2 N p U hU S hS).
Local Notation KL := (positive_function_lattice
  (@compactly_supported_continuous_functions R UT)).
Variable Z : choiceType.
Variable mu : set Z -> \bar R.
Hypothesis hm : is_measure mu.
Variable q : Z -> UT.
Variable xi : Z -> exterior_power X p.
Variable w : Z -> R.
Variable S : C.
Hypothesis hAction : forall psi : D,
  is_measure_integral mu (real_total_integrand
    (fun z => pairing (xi z) (tv psi (set_val (q z))))) (val S psi)%:E.
Hypothesis hSize : measure_almost_everywhere mu [set z | WN (xi z) <= w z].

(** Source for [slice_time_test_action_weight_bound]: the pointwise
    integrand bound in Federer 4.3.9 (2), p. 446, passes to the
    test value by comparison of real integrals, 2.4.4(5), p. 82.
    Supporting lemma, valid also for the constant scalar test one. *)
Local Lemma slice_time_test_action_weight_bound (g : UT -> R) a (psi : D) :
  (forall z, 0 <= g z) ->
  (forall z, CN (tv psi (set_val z)) <= g z) ->
  is_measure_integral mu (real_total_integrand (fun z => w z * g (q z))) a%:E ->
  val S psi <= a.
Proof.
move=> hg hPsi ha.
rewrite -lee_fin.
apply: (measure_integral_monotone hm (hAction psi) ha).
apply: (measure_almost_everywhere_mono hm _ hSize)=> z hz.
exists (pairing (xi z) (tv psi (set_val (q z))))%:E, (w z * g (q z))%:E.
rewrite !real_total_integrand_graph; split=> //; split=> //.
rewrite lee_fin.
apply: (le_trans (ler_norm _)).
apply: (le_trans (real_functional_norm_bound
  (@current_mass_pairing_norm R h2 N p (xi z)) (tv psi (set_val (q z))))).
apply: (le_trans (ler_wpM2l (real_seminorm_nonnegative hWN.1 (xi z))
  (hPsi (q z)))).
exact: (ler_wpM2r (hg (q z)) hz).
Qed.

(** Source for [slice_time_projected_variation_bound]: the two
    positive compact scalar-test bounds in Federer 4.3.9 (2),
    p. 445, follow from the actual representation on spatial
    tests by the variation criterion of 4.1.5, pp. 349–350. *)
Lemma slice_time_projected_variation_bound :
  (forall g, KL g -> exists a : R, is_measure_integral mu
    (real_total_integrand (fun z => w z * g (q z))) a%:E) ->
  rep S /\ forall (hS : rep S) g a b, KL g ->
    is_measure_integral mu (real_total_integrand (fun z => w z * g (q z))) a%:E ->
    is_measure_integral (variation S hS) (real_total_integrand g) b%:E ->
    b <= a.
Proof.
move=> hWeight.
pose hE := @current_smooth_space_laws R h2 N U hU p.
pose data := @distribution_domain_values R (real_norm_metric_space hNX) U
  (A_m X R^o p) D (smooth_test_values_hom hE).
have hTest g a (hg : KL g)
    (ha : is_measure_integral mu (real_total_integrand (fun z => w z * g (q z))) a%:E) :
    forall psi : D, (forall z, CN (data psi z) <= g z) -> val S psi <= a.
  move=> psi hPsi.
  exact: (@slice_time_test_action_weight_bound g a psi hg.2 hPsi ha).
split.
- apply: (@current_integration_finite_gauge_criterion R h2 N p U hU S).1.
  move=> g hg.
  have [a ha] := hWeight _ hg.
  have [b [hb _]] := @distribution_finite_gauge_from_test_bound R UT
    (A_m X R^o p) CN hCN D data (val S) g a hg.2 (hTest _ _ hg ha).
  by exists b.
- move=> hS g a b hg ha hb.
  have hLaws := @NormalisedCurrent.laws R h2 N p U hU S hS.
  have [c [hGauge hGa]] := normalised_distribution_original_gauge hLaws hg.
  have hEq : c = b := EFin_inj (measure_integral_unique hGa hb).
  have hB := @distribution_variation_least_finite_bound R UT
    (A_m X R^o p) CN D data (val S) g c%:E a hGauge (hTest _ _ hg ha).
  by rewrite -hEq -lee_fin.
Qed.

(** Source for [slice_time_projected_mass_bound]: use the unit
    test bound in Federer 4.3.9 (3), p. 446, to bound the actual
    mass of the projected contraction by the scalar integral
    of the target form norm against the controlling measure. *)
Lemma slice_time_projected_mass_bound a :
  is_measure_integral mu (real_total_integrand w) a%:E ->
  (@CurrentMass.value R h2 N p U hU S <= a%:E)%E.
Proof.
move=> ha.
apply: (extended_supremum_least (@CurrentMass.laws R h2 N p U hU S)).
move=> b [psi [hPsi <-]].
rewrite lee_fin.
apply: (@slice_time_test_action_weight_bound (fun _ => 1) a psi).
- by move=> _; exact: ler01.
- move=> z.
  exact: ((@current_global_comass_bound R h2 N p U (tv psi) 1).1
    hPsi (set_val z) (set_valP z)).
- have hFun : (fun z => w z * (1:R)) = w by apply: funext=> z; rewrite mulr1.
  by rewrite hFun.
Qed.
End SliceTimeTestVariation.
