(** Federer (1969), 4.5.6, pp. 478–479. The rectifiable
    characterization supplies the actual simple unit orientation
    and its associated approximate tangent plane on the
    positive upper-density set of a compact rectifiable current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology functions.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric
  HilbertFormCompactness ExteriorGrading ExteriorNorm SimpleElementary
  AssociatedSubspace ModuleQuotient
  PartialFunctionUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasurePushforward MetricDensities HausdorffMeasure
  MeasureApproximateTangentUP
  CurrentSpaces CurrentMassSealed CurrentMassBasic CurrentMassRepresentation
  CurrentIntegrationCriterion CurrentSupportGeometry CurrentWholeSupportClosed
  SmoothCompactSet RectifiableCurrentBasic CurrentOrientationSealed
  CurrentOrientationAlmost
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  EuclideanFullDomainMeasure
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  RectifiableCurrentCharacterisationUP RectifiableIntegerTangentEquivalence
  IntegerTangentDensityNormalised CurrentTangentPositiveDensityCarrier.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenCompactTangentOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hInner).
Local Notation hNX := (inner_norm_real_norm hInner).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space hInner).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) => @norm_full_domain_interior R X
  NX x).
Local Notation C := (@current_space R h2 n F hF m).
Local Notation V := (exterior_power X m).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation hH := (@hausdorff_measure_is_measure R IT m).
Local Notation Rep := (@is_integration_representable_current R h2 n m F hF).
Local Notation O Q hQ := (@CurrentOrientation.value R h2 n m F hF Q hQ).
Local Notation G Q hQ := (@CurrentOpenAmbientVariation.value R h2 n m F hF Q
  hQ).
Local Notation pt x := (@euclidean_full_domain_point R n x).
Local Notation spt := (@current_support R h2 n F hF m).

(** Source for [gauss_green_compact_tangent_orientation]: the
    exact form of 4.1.28(5) used at the tangent points of 4.5.6,
    with normalized exterior length and the original signed field. *)
Lemma gauss_green_compact_tangent_orientation (hm : (0 < m)%N)
    (Q : C) (hQ : Rep Q) :
  @is_rectifiable_current R h2 n F hF m Q ->
  measure_almost_everywhere_on H
    [set x : XT | (0 < @upper_metric_density R XT m (G Q hQ) x)%E]
    [set x : XT | exists (v : V) (q : nat), (0 < q)%N /\ simple v /\
      exterior_norm h2 hInner v = 1 /\ partial_function_graph (O Q hQ) (pt x) v
        /\
      partial_function_graph (@metric_density R XT m (G Q hQ)) x (q%:R)%:E /\
      measure_approximate_tangent_cone hNX (G Q hQ) m x = [set z |
        FedererSimple.T v z]].
Proof.
move=> hQR.
have [K hK] := hQR.
have hCompact : @compact XT (spt Q).
  exact: current_support_compact_bound (rectifiable_current_support hK).
have hInteger := (@rectifiable_integer_tangent_equivalence R h2 n m F hF Q
  hm hCompact).1 hQR.
have [_ [hQ' [_ hGeom]]] :=
  @integer_tangent_density_normalised_rectifiable R h2 n m F hF Q hCompact
    hInteger.
have eRep : hQ' = hQ by exact: Prop_irrelevance.
rewrite eRep in hGeom.
pose mu := @NormalisedCurrent.measure R h2 n m F hF Q hQ.
pose hMu := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n m
    F hF Q hQ)).
have hBoth := measure_almost_everywhere_and hMu hGeom
  (@current_orientation_unit_mass R h2 n m F hF Q hQ).
pose Good := [set x : XT | exists (v : V) (q : nat), (0 < q)%N /\ simple v /\
  exterior_norm h2 hInner v = 1 /\ partial_function_graph (O Q hQ) (pt x) v /\
  partial_function_graph (@metric_density R XT m (G Q hQ)) x (q%:R)%:E /\
  measure_approximate_tangent_cone hNX (G Q hQ) m x = [set z | FedererSimple.T v
    z]].
have hGood : measure_almost_everywhere (G Q hQ) Good.
  rewrite /measure_almost_everywhere current_open_ambient_variation_actual
    /measure_pushforward.
  apply: (measure_null_subset hMu _ hBoth)=> x hx [
    [v [q [hv [hS [hq [hD hCone]]]]]] [w [hw hUnit]]].
  have ew : w = v := partial_function_single_valued hw hv.
  rewrite ew in hUnit.
  apply: hx; exists v, q.
  split; first exact hq.
  split; first exact hS.
  split.
  - by rewrite -(@current_simple_vector_euclidean_norm R h2 n m v (fun _ =>
    hS)).
  split.
  - have ePoint : pt (set_val x) = x by apply: val_inj.
    by rewrite ePoint.
  by split.
pose Bad := [set x : XT | (0 < @upper_metric_density R XT m (G Q hQ) x)%E] `\`
  Good.
have hDom := @current_tangent_positive_density_dominated R h2 n m Q hQ hm
  hQR Bad (fun _ hx => hx.1).
have hGamma := @current_open_ambient_variation_measure R h2 n m F hF Q hQ.
have hBad := @measure_null_subset R XT (G Q hQ) hGamma Bad (~` Good)
  (fun _ hx => hx.2) hGood.
rewrite hBad in hDom.
change (H Bad = 0%E).
apply/eqP; by rewrite eq_le hDom (@measure_nonnegative R IT H hH Bad).
Qed.
End GaussGreenCompactTangentOrientation.
