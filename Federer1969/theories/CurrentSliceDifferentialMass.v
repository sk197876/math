(** Federer (1969), 4.2.1, p. 395: the sharp auxiliary
    mass estimate for contraction by a differential one-form.
    Compare every original unit-comass test action with the
    integral of L times the characteristic function of B.
    Neither the mass of B nor the support or global mass of T
    is assumed finite. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import ScalarCoefficients Hom TensorUP Bilinear
  RealNormUP RealFunctionalNormUP
  NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingForms
  AlternatingProduct AlternatingPairing PairingLinear CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentDualNorm CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMeasurableMultiplierUP CurrentMeasurableProducts
  CurrentContraction PartialFunctionBasic CurrentMassUP CurrentMassSealed
  CurrentGlobalComassBound
  ExtendedSupremumUP
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci
  MeasureIntegralUP MeasureIntegralComparison SummableRealFunctionUP
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureExtendedCharacteristicIntegral CurrentOneFormWedgeBound
  CurrentMeasurableSmoothAgreement SmoothCurrentExteriorDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OneFormDifferentialMass.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (fun d => A_m X R^o d).
Local Notation Z := (exterior_power X m.+1).
Local Notation NZ := (@current_vector_mass R h2 n m.+1).
Local Notation NY := (fun d => @current_form_comass R h2 n d).
Local Notation hNY := (fun d => @current_form_comass_real_norm R h2 n d).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m.+1).
Local Notation DT := (@current_test_space R h2 n U hU m).
Local Notation ev := (@current_test_value R h2 n U hU m).
Local Notation action := (@current_value R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n m.+1 U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m.+1 U hU T hT).
Local Notation eta := (@NormalisedCurrent.auxiliary_density R h2 n m.+1 U hU T hT).
Local Notation hNormal := (@NormalisedCurrent.laws R h2 n m.+1 U hU T hT).
Local Notation hm := (distribution_representation_measure
  (normalised_distribution_representation_laws hNormal)).

(** Source for [current_one_form_measurable_contraction_mass_bound]:
    the coefficient is supported in the measurable set B and has
    comass at most L there. The conclusion has exactly the factor L.
    On a nonempty B the coefficient bound itself forces 0<=L; on an
    empty B both sides are zero, so no separate sign premise is needed. *)
Theorem current_one_form_measurable_contraction_mass_bound
    (f : UT -> Y 1)
    (hf : is_locally_summable_current_field (hNY 1) mu f)
    (B : set UT) (hB : measure_measurable mu B) (L : R) :
  (forall x, B x -> NY 1 (f x) <= L) ->
  (forall x, ~ B x -> f x = 0) ->
  (M (@current_measurable_contraction R h2 n 1 m U hU T hT f hf)
    <= L%:E * mu B)%E.
Proof.
move=> hBound hOff.
pose S := @current_measurable_contraction R h2 n 1 m U hU T hT f hf.
apply: (extended_supremum_least (@CurrentMass.laws R h2 n m U hU S))
  => a [psi [hPsi <-]].
pose u := fun x : UT => pairing (eta x)
  (form_wedge h2 (scalar_bilinear R) (f x) (ev psi (set_val x))).
pose chi := @CharacteristicFunction.value R UT B.
pose c : \bar R := if pselect (exists x, B x) then L%:E else 0.
have hChi : is_characteristic_function B chi :=
  @CharacteristicFunction.laws R UT B.
have hAction := @current_measurable_contraction_action
  R h2 n 1 m U hU T hT f hf psi.
change (is_measure_integral mu (real_total_integrand u) (action S psi)%:E)
  in hAction.
have hC : (0 <= c)%E.
  rewrite /c; case: (pselect (exists x, B x)) => [[x hx]|hNone];
    last exact: lexx.
  rewrite lee_fin.
  exact: (le_trans (real_seminorm_nonnegative (hNY 1).1 (f x))
    (hBound x hx)).
have hCValue : (c * mu B)%E = (L%:E * mu B)%E.
  case: (pselect (exists x, B x)) => hSome.
  - have hc : c = L%:E.
      rewrite /c; case: (pselect (exists x, B x)) => hCase.
      * by [].
      * exfalso; exact: hCase hSome.
    by rewrite hc.
  - have hB0 : B = set0.
      apply/seteqP; split => x hx; last by [].
      exfalso; apply: hSome; by exists x.
    have hc : c = 0.
      rewrite /c; case: (pselect (exists x, B x)) => hCase.
      * exfalso; exact: hSome hCase.
      * by [].
    have hMuB0 : mu B = 0 by rewrite hB0 (measure_empty hm).
    by rewrite hc hMuB0 !mule0.
have hUpper : is_measure_integral mu
    (partial_function_total (fun x => (c * (chi x)%:E)%E)) (c * mu B)%E.
  exact: (@measure_nonnegative_extended_characteristic_integral
    R UT mu hm B chi c hChi hB hC).
have hPoint x : ((u x)%:E <= c * (chi x)%:E)%E.
  case: (pselect (B x)) => hx.
  - have hCval : c = L%:E.
      rewrite /c; case: (pselect (exists y, B y)) => hSome.
      * by [].
      * exfalso; apply: hSome; by exists x.
    have hTest : NY m (ev psi (set_val x)) <= 1.
      exact: ((@current_global_comass_bound R h2 n m U (ev psi) 1).1
        hPsi (set_val x) (set_valP x)).
    have hProduct : NY 1 (f x) * NY m (ev psi (set_val x)) <= L.
      have h := ler_wpM2l (real_seminorm_nonnegative (hNY 1).1 (f x)) hTest.
      rewrite mulr1 in h.
      exact: (le_trans h (hBound x hx)).
    have hWedge := @current_one_form_comass_wedge_bound R h2 n m
      (f x) (ev psi (set_val x)).
    have hPairing := real_functional_norm_bound
      (@current_mass_pairing_norm R h2 n m.+1 (eta x))
      (form_wedge h2 (scalar_bilinear R) (f x) (ev psi (set_val x))).
    have hDensity : NZ (eta x) * NY m.+1
        (form_wedge h2 (scalar_bilinear R) (f x) (ev psi (set_val x))) <=
        NY m.+1 (form_wedge h2 (scalar_bilinear R) (f x)
          (ev psi (set_val x))).
      have h := ler_wpM2r (real_seminorm_nonnegative (hNY m.+1).1
        (form_wedge h2 (scalar_bilinear R) (f x) (ev psi (set_val x))))
        (normalised_distribution_density_unit_bound hNormal x).
      by rewrite mul1r in h.
    rewrite hCval (characteristic_on_set hChi hx) mule1 lee_fin /u.
    apply: (le_trans (ler_norm _)).
    apply: (le_trans hPairing).
    apply: (le_trans hDensity).
    exact: (le_trans hWedge hProduct).
  - have hZero : u x = 0.
      rewrite /u (hOff x hx)
        (bil0l (@form_wedge_bilinear R h2 X R^o _ (scalar_bilinear R) 1 m) _).
      by rewrite -pairing_rightE linear0.
    by rewrite hZero (characteristic_off_set hChi hx) mule0.
have hOrder : measure_almost_everywhere mu
    (partial_extended_le_locus (real_total_integrand u)
      (partial_function_total (fun x => (c * (chi x)%:E)%E))).
  apply: (@measure_almost_everywhere_mono R UT mu hm setT _ _
    (measure_almost_everywhere_true hm)) => x _.
  exists (u x)%:E, (c * (chi x)%:E)%E; split.
  - by apply/real_total_integrand_graph.
  split; first by [].
  exact: hPoint.
have hCompare := measure_integral_monotone hm hAction hUpper hOrder.
by rewrite hCValue in hCompare.
Qed.
End OneFormDifferentialMass.

Section SmoothDifferentialMass.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (A_m X R^o 1).
Local Notation NY := (@current_form_comass R h2 n 1).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m.+1).
Local Notation E := (@current_smooth_space R h2 n U hU 0).
Local Notation ev := (@current_smooth_value R h2 n U hU 1).
Local Notation d := (@smooth_current_exterior_derivative R h2 n 0 U hU).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n m.+1 U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m.+1 U hU T hT).
Variable B : set UT.
Hypothesis hB : measure_measurable mu B.

(** Source for [current_smooth_differential_measurable_contraction_mass_bound]:
    the exterior differential of an actual smooth scalar coefficient, with
    its existing local variation-summability witness, has the sharp bound. *)
Theorem current_smooth_differential_measurable_contraction_mass_bound
    (chi : E) (L : R) :
  (forall x, B x -> NY (ev (d chi) (set_val x)) <= L) ->
  (forall x, ~ B x -> ev (d chi) (set_val x) = 0) ->
  (M (@current_measurable_contraction R h2 n 1 m U hU T hT
      (fun x => ev (d chi) (set_val x))
      (@current_smooth_form_variation_summable R h2 n 1 m U hU T hT (d chi)))
    <= L%:E * mu B)%E.
Proof.
move=> hBound hOff.
exact: (@current_one_form_measurable_contraction_mass_bound
  R h2 n m U hU T hT (fun x => ev (d chi) (set_val x))
  (@current_smooth_form_variation_summable R h2 n 1 m U hU T hT (d chi))
  B hB L hBound hOff).
Qed.

(** Source for [current_smooth_differential_contraction_mass_bound]:
    the same sharp estimate for the original smooth contraction; the
    measurable and smooth contractions agree by the existing public law. *)
Theorem current_smooth_differential_contraction_mass_bound
    (chi : E) (L : R) :
  (forall x, B x -> NY (ev (d chi) (set_val x)) <= L) ->
  (forall x, ~ B x -> ev (d chi) (set_val x) = 0) ->
  (M (@current_contraction R h2 n 1 m U hU (d chi) T)
    <= L%:E * mu B)%E.
Proof.
move=> hBound hOff.
rewrite -(@current_measurable_contraction_smooth_agreement
  R h2 n 1 m U hU T hT (d chi)).
exact: (@current_one_form_measurable_contraction_mass_bound
  R h2 n m U hU T hT (fun x => ev (d chi) (set_val x))
  (@current_smooth_form_variation_summable R h2 n 1 m U hU T hT (d chi))
  B hB L hBound hOff).
Qed.
End SmoothDifferentialMass.
