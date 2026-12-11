(** Federer (1969), 4.1.28, p. 385, conditions
    (4) and (5): a summable density gives finite
    mass. This supporting step uses the original
    test supremum of 4.1.7, p. 358, and
    integral comparison from 2.4.4(5), p. 82.
    The measure need not be Radon. The density
    retains its original partial domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP RealFunctionalNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing
  PairingLinear CurrentCoefficientNorms CurrentDualNorm CurrentSpaces
  CurrentGlobalComassSealed CurrentGlobalComassBound CurrentTestOutside
  CurrentMassUP CurrentMassSealed ExtendedSupremumUP
  PartialFunctionUP PartialFunctionPostcomposition PartialFunctionSourcePostcomposition
  PartialNormPower RealPower PartialExtendedOrderLoci ExtendedRealOrderTopology
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralComparison MeasureLpMembershipUP MeasureLoneNormIntegralGeneral
  MeasurableFunctionUP MeasurableNormedFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section PartialDensityMass.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation AN := (@current_form_comass R h2 n m).
Local Notation hAN := (@current_form_comass_real_norm R h2 n m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation DT := (@current_test_space R h2 n U hU m).
Local Notation ev := (@current_test_value R h2 n U hU m).
Local Notation action := (@current_value R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Variable gamma : set X -> \bar R.
Hypothesis hGamma : is_measure gamma.
Variable eta : partial_function X (real_norm_metric_space hVN).
Variable T : C.

(** Source for [current_partial_density_mass_bound]: supporting
    mass estimate for the density in 4.1.28(4),
    p. 385. Compare every original unit-comass test
    with the actual norm integrand and then take
    the original supremum. No local-finiteness or
    normalization condition is added to the measure. *)
Theorem current_partial_density_mass_bound (b : \bar R) :
  measure_almost_everywhere gamma (partial_function_domain eta) ->
  is_measure_integral gamma (partial_norm_power VN 1%R eta) b ->
  (forall phi : DT, is_measure_integral gamma
    (partial_function_source_postcompose eta
      (fun x v => ((pairing v (ev phi x))%:E : extended_real_line R)))
    (action T phi)%:E) ->
  (M T <= b)%E.
Proof.
move=> hDomain hNorm hAction.
apply: (extended_supremum_least (@CurrentMass.laws R h2 n m U hU T))
  => a [phi [hPhi <-]].
have hPoint (x : X) (v : V) : (pairing v (ev phi x) <= VN v)%R.
  have hComass : (AN (ev phi x) <= 1)%R.
    have [hInside | hOutside] := pselect (U x).
    - exact: (@current_global_comass_bound R h2 n m U (ev phi) 1%R).1 hPhi x hInside.
    - rewrite (@current_test_value_outside R h2 n m U hU phi x hOutside)
        (real_seminorm_zero hAN.1).
      exact: ler01.
  have hPairing := real_functional_norm_bound
    (@current_mass_pairing_norm R h2 n m v) (ev phi x).
  have hScale := ler_wpM2l (real_seminorm_nonnegative hVN.1 v) hComass.
  rewrite mulr1 in hScale.
  exact: le_trans (ler_norm _) (le_trans hPairing hScale).
have hOrder : measure_almost_everywhere gamma
    (partial_extended_le_locus
      (partial_function_source_postcompose eta
        (fun x v => ((pairing v (ev phi x))%:E : extended_real_line R)))
      (partial_norm_power VN 1%R eta)).
  apply: (@measure_almost_everywhere_mono R X gamma hGamma _ _ _ hDomain)
    => x [v hV].
  exists (pairing v (ev phi x))%:E,(VN v)%:E; split.
  - exists v; by split.
  split.
  - exists v; split; first exact: hV.
    by rewrite real_power_one_exponent //; exact: real_seminorm_nonnegative hVN.1 v.
  - rewrite lee_fin; exact: hPoint.
exact: (@measure_integral_monotone R X gamma hGamma _ _ _ _
  (hAction phi) hNorm hOrder).
Qed.

(** Source for [current_partial_summable_density_finite_mass]:
    summability in 4.1.28(4), p. 385, supplies
    the finite norm integral. This uses the
    already proved L1 norm formula, 2.4.12,
    p. 86, and the preceding original mass bound. *)
Theorem current_partial_summable_density_finite_mass :
  is_measure_lp_function gamma 1%R eta ->
  (forall phi : DT, is_measure_integral gamma
    (partial_function_source_postcompose eta
      (fun x v => ((pairing v (ev phi x))%:E : extended_real_line R)))
    (action T phi)%:E) ->
  (M T < +oo)%E.
Proof.
move=> hLp hAction.
have hNorm := @measurable_lone_norm_integral R X V VN hVN gamma hGamma eta hLp.2.1.1.
have hBound := current_partial_density_mass_bound
  (measurable_function_domain hLp.2.1.1) hNorm hAction.
exact: le_lt_trans hBound hLp.2.2.1.
Qed.
End PartialDensityMass.
