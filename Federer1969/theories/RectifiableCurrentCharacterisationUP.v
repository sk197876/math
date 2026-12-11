(** Federer (1969), 4.1.28, pp. 384–385:
    independent statements of conditions (2)–(5).
    Condition (1) is the preceding original
    is_rectifiable_current predicate. These definitions
    also expose the project's degree-zero extension.
    The equivalence theorem retains the positive-degree
    approximate-tangent convention of 3.2.16,
    p. 252; zero-degree boundary regressions
    are recorded separately. Every implication
    must discharge the original compact support
    hypothesis.
    The final variation identity is an additional
    conclusion, not an extra hypothesis in (5). *)
From mathcomp Require Import functions all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient SubspaceCarrier RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  ExteriorNorm AssociatedSubspace AlternatingForms AlternatingPairing
  CurrentDomain CurrentSpaces CurrentMassSealed CurrentIntegrationCriterion
  CurrentCoefficientNorms NormalisedCurrentSealed CurrentOrientationSealed
  LipschitzUP LipschitzBasic SmoothCompactSet FlatCurrentsUP
  CurrentFlatLipschitzPushforwardSealed OpenEuclideanCharacteristicCurrent
  IntegralCurrentClassesUP RectifiableCurrentApproximationUP
  EuclideanLebesgueDimensions HausdorffMeasure RectifiableSetUP
  MeasureUP MeasureAlmostUP MeasureIntegralUP MeasureRestriction MeasureLpMembershipUP
  MeasureApproximateTangentUP MetricDensities ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionSourcePostcomposition CurrentOpenAmbientVariationSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section CharacterisationStatements.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Source := (R_n R m).
Local Notation NS := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNS := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation ST := (real_norm_metric_space hNS).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Local Notation H := (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R n)) m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation DT := (@current_test_space R h2 n U hU m).
Local Notation ev := (@current_test_value R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation support := (@current_support R h2 n U hU m).

(** Source for [is_every_interior_index_rectifiable_current]:
    condition (2) of 4.1.28, p. 384.
    Every original compact K with spt T inside
    its ambient interior is quantified. This is
    not replaced by one chosen compact index. *)
Definition is_every_interior_index_rectifiable_current (T : C) : Prop :=
  forall K : smooth_compact_set hNX U,
    (forall x, support T x -> norm_domain_interior NX (smooth_compact_carrier K) x) ->
    @is_rectifiable_current_supported_in R h2 n m U hU K T.

(** Source for [is_single_chart_mass_approximable_current]:
    condition (3) of 4.1.28, p. 385.
    The source dimension is exactly m, the
    compact source is unsigned E^m restricted to A,
    and the map is Lipschitz on its original
    open source. The flat witness merely types
    the preceding actual image and will be
    derived from the compact characteristic source. *)
Definition is_single_chart_mass_approximable_current (T : C) : Prop :=
  forall epsilon : R, 0 < epsilon ->
  exists Z : set Source,
  exists hZ : forall x, Z x -> norm_domain_interior NS Z x,
  exists A : smooth_compact_set hNS Z,
  exists hA : measure_measurable (@euclidean_lebesgue_measure R m)
    (smooth_compact_carrier A),
  exists f : Source -> X,
  exists hImage : forall x, Z x -> U (f x),
  exists hLip : @is_metric_lipschitz R ST XT Z f,
  exists hFlat : @is_flat_current R h2 m m Z hZ
    (@open_euclidean_characteristic_current R h2 m Z hZ (smooth_compact_carrier A) hA),
    (M (T-@CurrentFlatLipschitzPushforward.value R h2 m n m Z U hZ hU
      f hImage (@metric_lipschitz_is_local R ST XT Z f hLip)
      (@open_euclidean_characteristic_current R h2 m Z hZ (smooth_compact_carrier A) hA)
      hFlat) < epsilon%:E)%E.

(** Source for [is_integer_tangent_density_current]:
    condition (4) of 4.1.28, p. 385.
    The actual partial Hausdorff-summable density has
    the original action, positive integer Euclidean
    length and associated approximate tangent almost
    everywhere on B contained in spt T.
    No density or tangent is chosen in this definition. *)
Definition is_integer_tangent_density_current (T : C) : Prop :=
  exists B : set X, measure_measurable H B /\
    @is_measure_m_rectifiable R (inner_metric_space (@euclidean_inner_productP R n)) H m B /\ B `<=` support T /\
    exists eta : partial_function X (real_norm_metric_space hVN),
      is_measure_lp_function (measure_restrict H B) 1%R eta /\
      (forall phi : DT, is_measure_integral (measure_restrict H B)
        (partial_function_source_postcompose eta
          (fun x v => ((pairing v (ev phi x))%:E : extended_real_line R)))
        (@current_value R h2 n U hU m T phi)%:E) /\
      measure_almost_everywhere_on H B [set x |
        exists v : V, exists q : nat, partial_function_graph eta x v /\
          simple v /\ (0 < q)%N /\ EN v = q%:R /\
          measure_approximate_tangent_cone hNX (measure_restrict H B) m x =
            [set z | FedererSimple.T v z]].

(** Source for [is_integer_normalised_rectifiable_current]:
    condition (5) of 4.1.28, p. 385,
    using the actual original variation and maximal
    partial orienting field. The representation evidence
    only types those earlier objects; finite mass
    will supply it in the proof of the
    characterization. The final measure identity is
    deliberately stated separately from this condition. *)
Definition is_integer_normalised_rectifiable_current (T : C) : Prop :=
  (M T < +oo)%E /\
  exists hT : @is_integration_representable_current R h2 n m U hU T,
    let gamma := @CurrentOpenAmbientVariation.value R h2 n m U hU T hT in
    let mu := @NormalisedCurrent.measure R h2 n m U hU T hT in
    let orientation := @CurrentOrientation.value R h2 n m U hU T hT in
    @is_measure_m_rectifiable R XT gamma m U /\
    measure_almost_everywhere mu [set x : UT |
      exists v : V, exists q : nat, partial_function_graph orientation x v /\
        simple v /\ (0 < q)%N /\
        partial_function_graph (@metric_density R XT m gamma) (set_val x) (q%:R)%:E /\
        measure_approximate_tangent_cone hNX gamma m (set_val x) =
          [set z | FedererSimple.T v z]].
End CharacterisationStatements.
