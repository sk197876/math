(** Federer (1969), 4.1.7, pp. 355-358, supporting the postscript of
    4.2.3, p. 400: for a representable current T and a real number
    c<>0, the variation measure of cT is |c| times the variation
    measure of T, on every ||T|| measurable set of finite ||T||
    measure.  The current cT is the product of T and the constant
    function c (4.1.7, p. 356), which has the density c vec T with
    respect to ||T||; the identity follows from the unit density of
    vec T and the density formula for ||cT||. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LocalUniquenessExample ExteriorGrading AlternatingForms AlternatingPairing
  CurrentCoefficientNorms
  CurrentDomain CurrentSpaces CurrentEvaluation CurrentPointEvaluation
  CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMeasurableMultiplierUP CurrentMeasurableMultiplierSealed
  CurrentMeasurableMultiplierRepresentation CurrentMeasurableRestriction
  CurrentPositiveUnitRepresentation ContinuousRadonFieldLocalIntegral
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatBoxScaledVariation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation eta := (@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Local Notation hOriginal := (@NormalisedCurrent.laws R h2 n m U hU T hT).
Local Notation hBase := (normalised_distribution_representation_laws hOriginal).
Local Notation hm := (distribution_representation_measure hBase).
Local Notation hr := (distribution_representation_radon hBase).
Variable c : R.

(** Source for [flat_box_scaled_representation]: the current cT has
    the density c vec T with respect to ||T||, Federer 4.1.7, p. 356
    (the product of T and the constant function c). *)
Lemma flat_box_scaled_representation :
  @is_current_integration_representation R h2 n m U hU (c *: T) mu
    (fun x => c *: eta x).
Proof.
have hField : is_locally_summable_current_field
    (@scalar_absolute_value_norm R) mu (fun _ : UT => (c : R^o)).
  apply: (@continuous_radon_field_locally_summable R UT R^o
    (fun a : R^o => `|a|) (@scalar_absolute_value_norm R) mu hm hr).
  exact: cst_continuous.
pose S := @CurrentMeasurableMultiplier.value R h2 n m m U hU R^o
  (fun a : R^o => `|a|) (@scalar_absolute_value_norm R)
  (@scalar_norm_separable R) (fun z (a : R^o) => a *: z)
  (@current_density_scalar_multiplication_bounded R h2 n m) T hT
  (fun _ => c) hField.
have hRep := @current_measurable_multiplier_representation R h2 n m m U hU
  R^o (fun a : R^o => `|a|) (@scalar_absolute_value_norm R)
  (@scalar_norm_separable R) (fun z (a : R^o) => a *: z)
  (@current_density_scalar_multiplication_bounded R h2 n m) T hT
  (fun _ => c) hField.
suff <- : S = c *: T by exact: hRep.
apply: (@current_values_extensional R h2 n m U hU)=> phi.
have hS := distribution_representation_action hRep phi.
have hTphi := distribution_representation_action hBase phi.
have hScaled := @real_total_integral_scale R UT mu hm _ _ c hTphi.
rewrite current_value_scale.
apply: EFin_inj; apply: (measure_integral_unique hS).
move: hScaled; congr (is_measure_integral _ _ _).
congr real_total_integrand; apply: funext=> x /=.
by rewrite linearZ.
Qed.

Hypothesis hc : c != 0.
Hypothesis hcT : @is_integration_representable_current R h2 n m U hU (c *: T).
Local Notation muc := (@NormalisedCurrent.measure R h2 n m U hU (c *: T) hcT).

(** Source for [flat_box_scaled_variation]: ||cT||(A)=|c| ||T||(A)
    for every ||T|| measurable set A with ||T||(A)<oo, Federer 4.1.7,
    pp. 356-358. *)
Theorem flat_box_scaled_variation (A : set UT) (mass : R) :
  measure_measurable mu A -> mu A = mass%:E -> muc A = (`|c| * mass)%:E.
Proof.
move=> hA hMass.
have hC : 0 < `|c| by rewrite normr_gt0.
have hRep : @is_current_integration_representation R h2 n m U hU (c *: T) mu
    (fun x => `|c| *: (Num.sg c *: eta x)).
  have -> : (fun x => `|c| *: (Num.sg c *: eta x)) = (fun x => c *: eta x).
    by apply: funext=> x; rewrite scalerA mulrC -numEsg.
  exact: flat_box_scaled_representation.
have hUnit : measure_almost_everywhere mu
    [set x | VN (Num.sg c *: eta x) = 1].
  apply: (measure_almost_everywhere_mono hm _
    (normalised_distribution_density_unit_norm hOriginal))=> x hx.
  by rewrite /= (real_seminorm_scale hVN.1) hx mulr1 normr_sg hc.
exact: (@current_positive_unit_finite_set_mass R h2 n m U hU mu
  (fun x => Num.sg c *: eta x) `|c| hC (c *: T) hRep hUnit hcT A mass
  hA hMass).
Qed.
End FlatBoxScaledVariation.
