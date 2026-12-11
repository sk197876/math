(** Zero-degree extension check for Federer (1969),
    4.1.28(5), p. 385. The actual
    doubled positive point current has density
    two and its original maximal orientation
    is the literal scalar unit. This
    evaluates the project's zero-tangent extension;
    it does not assert that the
    printed positive-degree tangent definition includes zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ZeroDimensionalCoefficients ExteriorGrading ExteriorPowers
  AlternatingForms AlternatingZero AlternatingPairing SimpleZeroDegree AssociatedSubspace
  CurrentDomain CurrentSpaces CurrentDirac CurrentDiracDensity CurrentDiracRadonRepresentation
  CurrentPointEvaluation CurrentCoefficientNorms CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  CurrentMassSealed CurrentMassRepresentation NormalisedCurrentSealed CurrentOrientationSealed
  CurrentOrientationAlmost CurrentMultivectorDual MultivectorDualSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  RectifiableCurrentCharacterisationUP RectifiableSetUP RectifiableElementary
  ZeroAmbientCurrentPointData ZeroAmbientMeasureGeometry FiniteZeroHausdorffPointData
  HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  FiniteMeasureBoundedNorm SummableRealFunctionUP PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourcePostcomposition MetricDensities MeasureApproximateTangentUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section DoubleZeroPointNormalised.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X := (R_n R 0%N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 0%N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R 0%N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation U := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R 0%N U).
Local Notation V := (exterior_power X 0%N).
Local Notation C := (@current_space R h2 0%N U hU 0%N).
Local Notation P := (@dirac_current R h2 0%N U hU 0).
Local Notation T := ((2:R)*:P).
Local Notation unit := (@current_scalar_multivector_unit R 0%N).
Local Notation action := (@current_value R h2 0%N U hU 0%N).
Local Notation ev := (@current_test_value R h2 0%N U hU 0%N).

(** Source for [double_zero_point_normalised_orientation]:
    the actual original orientation of twice
    the positive Dirac is the scalar
    unit almost everywhere, for every original
    representability witness. Only the public Radon
    action and total-mass laws are used.
    Degree-zero comparison with Federer 4.1.28(5), p. 385. *)
Lemma double_zero_point_normalised_orientation
    (hT : @is_integration_representable_current R h2 0%N 0%N U hU T) :
  (@NormalisedCurrent.measure R h2 0%N 0%N U hU T hT) setT=(2:R)%:E /\
  measure_almost_everywhere (@NormalisedCurrent.measure R h2 0%N 0%N U hU T hT)
    [set x : UT | partial_function_graph
      (@CurrentOrientation.value R h2 0%N 0%N U hU T hT) x unit].
Proof.
pose mu := @NormalisedCurrent.measure R h2 0%N 0%N U hU T hT.
pose k := @NormalisedCurrent.auxiliary_density R h2 0%N 0%N U hU T hT.
pose hNormal := @NormalisedCurrent.laws R h2 0%N 0%N U hU T hT.
pose hBase := normalised_distribution_representation_laws hNormal.
have hMu : is_measure mu := distribution_representation_measure hBase.
have hTotal : mu setT=(2:R)%:E.
  exact: (eq_trans (esym (@current_represented_mass_total R h2 0%N 0%N U hU T hT))
    (@double_zero_point_exact_mass R h2)).
pose o := @current_dirac_domain_point R 0%N U 0 Logic.I.
have hPoint (x : UT) : x=o.
  apply: val_inj; exact: zero_coordinate_vector.
have hK (x : UT) : k x=k o := congr1 k (hPoint x).
pose c : R := exterior_zeroth_inverse X (k o).
have hScalar : k o=c*:unit.
  have hInverse : exterior_zeroth_inclusion X c=k o := exterior_zeroth_inverseK (k o).
  rewrite -hInverse.
  change (exterior_zeroth_inclusion X c=c*:exterior_zeroth_inclusion X 1).
  by rewrite -linearZ; change (exterior_zeroth_inclusion X c=
    exterior_zeroth_inclusion X (c*1)); rewrite mulr1.
have [phi [hForm _]] := @zero_ambient_current_unit_test R h2.
have hValue : action T phi= 2.
  by rewrite current_value_scale dirac_current_evaluation (hForm 0) zero_formK mulr1.
have hAction : is_measure_integral mu (real_total_integrand
    (fun x : UT => @MultivectorDual.evaluation R X 0%N (k x) (ev phi (set_val x))))
    (action T phi)%:E := distribution_representation_action hBase phi.
have hPairing : (fun x : UT => @MultivectorDual.evaluation R X 0%N (k x) (ev phi (set_val x))) =
    (fun x : UT => pairing (k x) (ev phi (set_val x))).
  apply: funext=> x; exact: (@MultivectorDual.laws R X 0%N (k x) (ev phi (set_val x))).
rewrite hPairing in hAction.
have hFunction : (fun x : UT => pairing (k x) (ev phi (set_val x)))=(fun _ => c).
  apply: funext=> x.
  rewrite (hK x) hScalar (hForm (set_val x))
    (bilZl (@pairing_bilinear R X R^o 0%N))
    current_scalar_multivector_unit_pairing zero_formK.
  change (c*1=c); exact: mulr1.
rewrite hFunction hValue in hAction.
have hConstant := @finite_measure_constant_integral R UT mu hMu 2 c hTotal.
have hRealConstant : is_measure_integral mu (real_total_integrand (fun _ : UT => c))
    (c*2)%R%:E.
  apply: (measure_integral_graph_equivalent _ hConstant)=> x z.
  rewrite real_total_integrand_graph; by split.
have hC : c= 1.
  have h := EFin_inj (measure_integral_unique hRealConstant hAction); by lra.
have hUnit (x : UT) : k x=unit by rewrite (hK x) hScalar hC scale1r.
split; first exact: hTotal.
have hOriginal := @current_orientation_normalised_agreement R h2 0%N 0%N U hU T hT.
apply: (measure_almost_everywhere_mono hMu _ hOriginal)=> x hX.
by rewrite -(hUnit x).
Qed.

(** Source for [double_zero_point_normalised_zero_extension]:
    the actual doubled positive point satisfies
    condition (5) with the project's zero-degree
    density and tangent extensions. The original
    maximal orientation and its original measure
    are retained, rather than a replacement field.
    Degree-zero comparison with Federer 4.1.28(5), p. 385. *)
Theorem double_zero_point_normalised_zero_extension :
  @is_integer_normalised_rectifiable_current R h2 0%N 0%N U hU T.
Proof.
have hMass : (@CurrentMass.value R h2 0%N 0%N U hU T=(2:R)%:E) :=
  @double_zero_point_exact_mass R h2.
have hFinite : (@CurrentMass.value R h2 0%N 0%N U hU T< +oo)%E by rewrite hMass ltry.
have hT := @current_finite_mass_representation R h2 0%N 0%N U hU T hFinite.
pose gamma := @CurrentOpenAmbientVariation.value R h2 0%N 0%N U hU T hT.
pose mu := @NormalisedCurrent.measure R h2 0%N 0%N U hU T hT.
have hGamma : is_measure gamma := @current_open_ambient_variation_measure R h2 0%N 0%N U hU T hT.
have hTotal : gamma setT=(2:R)%:E.
  exact: (eq_trans (@current_open_ambient_variation_total R h2 0%N 0%N U hU T hT) hMass).
have hRect : @is_measure_m_rectifiable R XT gamma 0%N U.
  split; last by change (is_true (gamma setT< +oo)%E); rewrite hTotal ltry.
  split; first exact: hGamma.
  exists U; split.
  - apply: (@rectifiable_countably_rectifiable R XT 0%N U).
    have hSet : U=[set (0:X)].
      apply/seteqP; split=> x _; first exact: zero_coordinate_vector; exact: Logic.I.
    rewrite hSet; exact: finite_set1.
  - by rewrite /measure_almost_included setDv (measure_empty hGamma).
have [_ hOrientation] := double_zero_point_normalised_orientation hT.
have hMu : is_measure mu := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 0%N 0%N U hU T hT)).
split; first exact: hFinite.
exists hT; split; first exact: hRect.
apply: (measure_almost_everywhere_mono hMu _ hOrientation)=> x hGraph.
exists unit,2%N; split; first exact: hGraph.
split; first exact: (simple_zero_iff unit).2 erefl.
split; first by [].
split.
- exact: (@zero_ambient_metric_density_total R gamma 2 hTotal (set_val x)).
- apply: (@zero_ambient_positive_measure_tangent R gamma 2 hTotal (set_val x)).
  by rewrite ltr0n.
Qed.
End DoubleZeroPointNormalised.
