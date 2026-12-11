(** Federer (1969), 4.1.28, p. 386:
    a mass-summable series of original
    integer tangent-density currents has an
    integer tangent-density mass limit in
    positive degree. Only the limit's
    original compact support is assumed.
    The union of the countably many carriers has finite
    Hausdorff measure. Intersect it with the nonzero locus
    of the sum and the support of the limit current. The
    individual terms may have different compact supports. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorNorm AssociatedSubspace AlternatingPairing CurrentCoefficientNorms
  CurrentVectorCompleteness CurrentSpaces CurrentMassSealed CurrentMassBasic CurrentMassConvergenceUP
  CurrentDensityUP CurrentLipschitzHausdorffDensity CurrentOpenTotalDensityArithmetic
  RectifiableCurrentCharacterisationUP IntegerTangentDensityMassData
  SummableRectifiableCarrierUnion IntegerDensitySeriesCarrierGeometry
  IntegerAreaDensitySupportCarrier CurrentTotalDensityCarrierAction
  CurrentSummableDensitySeries HausdorffMeasure RectifiableSetUP
  MeasureUP MeasureBasic MeasureRestriction MeasureCountableClosure
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureLpMembershipUP MeasureLpConvergence MeasureApproximateTangentUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourcePostcomposition
  SummableRealFunctionUP NonnegativeSum SummableFieldSealed SummableFieldLaws
  SummableFieldIntegral SummableFieldRepresentation SummableFieldPrefixMetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section IntegerTangentDensitySeries.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation hH := (@hausdorff_measure_is_measure R IT m).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation W := (@SummableField.space R XT V VN hVN H hH).
Local Notation value := (@summable_field_value R XT V VN hVN H hH).
Local Notation size := (@summable_field_size R XT V VN hVN H hH).

(** Source for [majorised_integer_tangent_density_series]:
    the actual density series in the
    implication (3) to (4), 4.1.28,
    p. 386. The real summable bounds
    are the original residual-series bounds;
    they add no compactness, normality or
    representation premise to the summands. *)
Theorem majorised_integer_tangent_density_series (Q : nat -> C) (a : nat -> R) (T : C) :
  (0<m)%N -> @compact XT (@current_support R h2 n U hU m T) ->
  (forall i, @is_integer_tangent_density_current R h2 n m U hU (Q i)) ->
  (forall i, 0<=a i) ->
  (nonnegative_sum setT (fun i => (a i)%:E)< +oo)%E ->
  (forall i, (M (Q i)<=(a i)%:E)%E) ->
  @is_current_mass_sequence_limit R h2 n m U hU (fun k => \sum_(i<k) Q i) T ->
  @is_integer_tangent_density_current R h2 n m U hU T.
Proof.
move=> hM hCompact hInteger hA hFinite hMass hMassLimit.
have [B hFields] := choice (fun i : nat =>
  @integer_tangent_density_mass_data R h2 n m U hU (Q i) (hInteger i)).
have [f hData] := choice hFields.
have hB i : measure_measurable H (B i) := (hData i).1.
have hRect i : @is_measure_m_rectifiable R IT H m (B i) := (hData i).2.1.
have hSupport i : B i `<=` (@current_support R h2 n U hU m (Q i)) :=
  (hData i).2.2.1.
have hOff i : forall x, ~B i x -> f i x=0 := (hData i).2.2.2.1.
have hLp i : is_measure_lp_function H 1%R
    (partial_function_total (fun x => (f i x : real_norm_metric_space hVN))) :=
  (hData i).2.2.2.2.1.
have hNorm i : is_measure_integral H (real_total_integrand (fun x => VN (f i x))) (M (Q i)) :=
  (hData i).2.2.2.2.2.1.
have hCarrierBound i : (H (B i)<=M (Q i))%E := (hData i).2.2.2.2.2.2.1.
have hAction i : @current_open_total_density_action R h2 n m U hU H (f i) (Q i) :=
  (hData i).2.2.2.2.2.2.2.1.
have hGeometry i : measure_almost_everywhere_on H (B i) [set x | exists q : nat,
    simple (f i x) /\ (0<q)%N /\ EN (f i x)=q%:R /\
      measure_approximate_tangent_cone hNX (measure_restrict H (B i)) m x=
        [set z | FedererSimple.T (f i x) z]] :=
  (hData i).2.2.2.2.2.2.2.2.
have hRepresentatives i : exists u : W, value u=f i.
  have [u [hValues _]] := @summable_total_field_representative R XT V VN hVN H hH
    (fun x => (f i x : real_norm_metric_space hVN)) (hLp i).
  by exists u.
have [u hValues] := choice hRepresentatives.
have hSize i : (size (u i))%:E=M (Q i).
  have hI := @summable_field_size_integral R XT V VN hVN H hH (u i).
  rewrite (hValues i) in hI.
  exact: measure_integral_unique hI (hNorm i).
have hBound i : size (u i)<=a i.
  have h := hMass i; by rewrite -(hSize i) lee_fin in h.
have hUAction i : @current_open_total_density_action R h2 n m U hU H
    (value (u i)) (Q i).
  by rewrite (hValues i).
have [w [hSumAction [hLpLimit hPointwise]]] :=
  @full_summable_density_series_limit R h2 n m U hU H hH
    (@current_area_hausdorff_measure_open_measurable R n m)
    u a Q T hA hFinite hBound hUAction hMassLimit.
pose g := value w.
pose Bprime := \bigcup_(i in setT) B i.
have hBprime : measure_measurable H Bprime.
  exact: (@measure_measurable_countable_union R X nat H hH setT B
    (countableP _) (fun i _ => hB i)).
have hBiBprime i : B i `<=` Bprime.
  by move=> x hx; exists i.
have hRectBprime : @is_measure_m_rectifiable R IT H m Bprime.
  exact: (@summable_rectifiable_carrier_union R IT nat m H setT B
    (fun i => (a i)%:E) hH (countableP _) (fun i _ => hRect i)
    (fun i _ => le_trans (hCarrierBound i) (hMass i)) hFinite).
have hBprimeU : Bprime `<=` U.
  move=> x [i _ hBX]; exact: (@hSupport i x hBX).1.
have hActualPointwise : measure_almost_everywhere H [set x |
    (fun k => (\sum_(i<k) f i x : real_norm_metric_space hVN)) @ \oo --> (g x : real_norm_metric_space hVN) /\
    (nonnegative_sum setT (fun i => (VN (f i x))%:E)< +oo)%E].
  apply: (measure_almost_everywhere_mono hH _ hPointwise)=> x [hCvg hFiniteAt].
  have hPrefixes : (fun k => value (\sum_(i<k) u i) x)=
      (fun k => \sum_(i<k) f i x).
    apply: funext=> k; rewrite full_summable_field_value_prefix.
    apply: eq_bigr=> i _; by rewrite (hValues i).
  have hNorms : (fun i => (VN (value (u i) x))%:E)=
      (fun i => (VN (f i x))%:E).
    apply: funext=> i; by rewrite (hValues i).
  split; first by rewrite -hPrefixes.
  by rewrite -hNorms.
have [hSumOff hSumGeometry] := @integer_density_series_carrier_geometry R h2 n m hM
  B f Bprime g hB hBprime hBiBprime hRectBprime.2 hOff hGeometry hActualPointwise.
have [hSumLp hCarrierAction] := @current_total_density_carrier_action R h2 n m
  H hH Bprime hBprime g U hU T
  (@summable_field_lone R XT V VN hVN H hH w) hSumOff hSumAction.
have hPartialGeometry : measure_almost_everywhere_on H Bprime [set x |
    exists v : V, partial_function_graph
      (partial_function_total (fun y => (g y : real_norm_metric_space hVN))) x v /\
    simple v /\ (v!=0 -> exists q : nat, (0<q)%N /\ EN v=q%:R /\
      measure_approximate_tangent_cone hNX (measure_restrict H Bprime) m x=
        [set z | FedererSimple.T v z])].
  have hG := (measure_almost_everywhere_on_implication H Bprime _).1 hSumGeometry.
  apply: (measure_almost_everywhere_on_implication H Bprime _).2.
  apply: (measure_almost_everywhere_mono hH _ hG)=> x hX hBX.
  have [hSimple hAt] := hX hBX.
  exists (g x); split; first reflexivity; by split.
exact: (@integer_area_density_support_carrier R h2 n m U hU T hCompact
  Bprime hBprime hRectBprime hBprimeU
  (partial_function_total (fun x => (g x : real_norm_metric_space hVN)))
  hSumLp hCarrierAction hPartialGeometry).
Qed.

(** Source for [summable_integer_tangent_density_series]:
    the same original series assertion stated
    with finite sum of the series of
    the original masses, 4.1.28, p. 386.
    Each finite real mass and the
    majorants used internally are derived from
    that sum, not assumed separately. *)
Theorem summable_integer_tangent_density_series (Q : nat -> C) (T : C) :
  (0<m)%N -> @compact XT (@current_support R h2 n U hU m T) ->
  (forall i, @is_integer_tangent_density_current R h2 n m U hU (Q i)) ->
  (nonnegative_sum setT (fun i => M (Q i))< +oo)%E ->
  @is_current_mass_sequence_limit R h2 n m U hU (fun k => \sum_(i<k) Q i) T ->
  @is_integer_tangent_density_current R h2 n m U hU T.
Proof.
move=> hM hCompact hInteger hFinite hLimit.
have hEach i : exists a : R, 0<=a /\ M (Q i)=a%:E.
  apply: current_finite_mass_value.
  exact: le_lt_trans (@nonnegative_sum_term R nat setT (fun j => M (Q j)) i Logic.I)
    hFinite.
have [a hA] := choice hEach.
have hFiniteA : (nonnegative_sum setT (fun i => (a i)%:E)< +oo)%E.
  have hEqual : (fun i => (a i)%:E)=(fun i => M (Q i)).
    apply: funext=> i; exact: esym (hA i).2.
  by rewrite hEqual.
apply: (@majorised_integer_tangent_density_series Q a T hM hCompact hInteger
  (fun i => (hA i).1) hFiniteA _ hLimit)=> i.
by rewrite (hA i).2.
Qed.
End IntegerTangentDensitySeries.
