(** Federer (1969), 4.1.28(4)–(5), p. 385:
    pass the original summable Hausdorff density
    to the actual Radon representation on U.
    The supporting trace argument uses 2.4.18,
    p. 90, and the preceding current
    density laws of 4.1.7, pp. 357–358.
    It retains arbitrary open U and the
    original test space, including empty U. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  AlternatingForms AlternatingPairing CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentMultivectorDual MultivectorDualSealed CurrentIntegrationCriterion
  OpenCurrentDensityUP CurrentDensityNormMeasurable DistributionIntegrationRepresentationUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  MeasureUP MeasureBasic MeasureAlmostUP MeasurePushforward MeasureRestriction
  MeasureNullModification BorelRegularMeasureUP RadonMeasureUP RadonBorelRegularity TopologicalBorel
  OpenSubspaceMeasure SubspaceBorelRegularMeasure OpenSubspaceMeasurablePullback
  CurrentFiniteBorelTraceRadon MeasureLpMembershipUP MeasureLpNorm MeasureLoneNormIntegral
  TotalVectorNormIntegrability MeasureIntegralUP MeasureIntegralGraphEquivalence
  InjectivePushforwardIntegral CovariantMeasureImage SummableRealFunctionUP
  SummableSubsetRestriction MeasureSubsetIntegral ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section CarriedLoneTrace.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Variable gamma : set X -> \bar R.
Hypothesis hGamma : is_measure gamma.
Hypothesis hRegular : @is_borel_regular_measure R XT gamma.
Hypothesis hFinite : (gamma setT < +oo)%E.
Hypothesis hCarried : gamma (~` U) = 0%E.
Local Notation tau := (@open_subspace_measure R XT U gamma).
Let hTau : is_measure tau := @subspace_image_measure_laws R XT U gamma hGamma.
Let hTauRadon : @is_radon_measure R UT tau :=
  @current_finite_borel_trace_radon R n U hU gamma hGamma hRegular hFinite.

(** Source for [current_carried_lone_trace_pushforward]:
    the original carrier measure is exactly
    recovered from its U trace, supporting
    4.1.28(4)–(5), p. 385. Zero mass
    outside U suffices; no properness of
    its ambient inclusion is assumed. *)
Lemma current_carried_lone_trace_pushforward :
  measure_pushforward (@set_val XT U) tau = gamma.
Proof.
rewrite open_subspace_measure_pushforward.
apply: funext => A; rewrite /measure_restrict.
apply: (@measure_null_modification_value R X gamma hGamma _ _ (~` U) hCarried)
  => x hNot.
have hInside : U x by apply: contrapT => hOutside; exact: hNot hOutside.
split=> [[_ hx] | hx]; first exact: hx.
by split.
Qed.

Variable g : X -> V.
Hypothesis hLp : is_measure_lp_function gamma 1%R
  (partial_function_total (fun x => (g x : real_norm_metric_space hVN))).
Local Notation xi := (fun x : UT => g (set_val x)).

(** Source for [current_carried_lone_trace_norm_integral]:
    the actual total mass-norm integral on U
    is finite, supporting 4.1.28, p. 385.
    The original ambient L1 integral is
    transported by the preceding exact image law. *)
Lemma current_carried_lone_trace_norm_integral :
  is_measure_summable tau (real_total_integrand (fun x : UT => VN (xi x))).
Proof.
pose f := partial_function_total (fun x => (g x : real_norm_metric_space hVN)).
have hNonnegative := @measure_lp_norm_nonnegative R X V VN hVN gamma 1%R f
  hGamma hLp.1 hLp.2.1.1.
have hNumber : measure_lp_norm gamma VN 1%R f \is a fin_num.
  rewrite (ge0_fin_numE hNonnegative); exact: hLp.2.2.1.
pose b := fine (measure_lp_norm gamma VN 1%R f).
have hValue : measure_lp_norm gamma VN 1%R f = b%:E by rewrite /b fineK.
have hNorm := @measure_lone_norm_integral R X V VN hVN gamma hGamma f hLp.
rewrite hValue in hNorm.
have hAmbient : is_measure_integral gamma
    (real_total_integrand (fun x => VN (g x))) b%:E.
  exact: (@measure_integral_graph_equivalent R X gamma _ _ b%:E
    (@total_vector_norm_power_one_graph R X V VN hVN g) hNorm).
have hInclusion : injective (@set_val XT U) by move=> a b' h; exact: val_inj h.
have hImage : is_measure_integral (measure_pushforward (@set_val XT U) tau)
    (real_total_integrand (fun x => VN (g x))) b%:E.
  by rewrite current_carried_lone_trace_pushforward.
have hPull := (@injective_pushforward_integral_iff R UT XT tau hTau
  (@set_val XT U) (real_total_integrand (fun x => VN (g x))) hInclusion b%:E).2 hImage.
exists b; apply: (measure_integral_graph_equivalent _ hPull) => x a.
by rewrite precompose_total_integrand_graph real_total_integrand_graph.
Qed.

(** Source for [current_carried_lone_trace_field]: the
    preceding locally integrable density hypotheses of
    4.1.7, pp. 356–358, hold for
    the actual L1 carrier density used in
    4.1.28(4), p. 385. Only compact
    subset integrals on the original U occur. *)
Theorem current_carried_lone_trace_field :
  @is_locally_integrable_open_current_density R h2 n m U tau xi.
Proof.
split.
- have hNorm := @open_subspace_total_measurable_pullback R XT U gamma hGamma
    (real_norm_metric_space hVN) (fun x => (g x : real_norm_metric_space hVN))
    hLp.2.1.1.
  exact: (@current_density_weak_topology_measurable R h2 n m UT tau hTau xi hNorm).
- move=> K hK.
  have hKMeasurable : measure_measurable tau K :=
    @radon_compact_measurable R UT tau hTau hTauRadon K hK.
  exact: (@summable_measurable_zero_extension R UT tau hTau K
    (real_total_integrand (fun x : UT => VN (xi x))) hKMeasurable
    current_carried_lone_trace_norm_integral).
Qed.

(** Source for [current_carried_lone_trace_representation]:
    the all-test action in 4.1.28(4),
    p. 385, supplies the preceding actual
    Radon integration representation of 4.1.7.
    The original current and its entire test
    domain are retained, rather than replaced
    by a current with the same mass bound. *)
Theorem current_carried_lone_trace_representation
    (T : @current_space R h2 n U hU m) :
  (forall phi : @current_test_space R h2 n U hU m,
    is_measure_integral gamma
      (real_total_integrand (fun x => pairing (g x)
        (@current_test_value R h2 n U hU m phi x)))
      (@current_value R h2 n U hU m T phi)%:E) ->
  @is_current_integration_representation R h2 n m U hU T tau xi.
Proof.
move=> hAction.
have hField := current_carried_lone_trace_field.
constructor.
- exact: hTau.
- exact: hTauRadon.
- exact: hField.1.
- exact: hField.2.
- move=> phi.
  have hInclusion : injective (@set_val XT U) by move=> a b h; exact: val_inj h.
  have hImage := hAction phi.
  rewrite -current_carried_lone_trace_pushforward in hImage.
  have hPull := (@injective_pushforward_integral_iff R UT XT tau hTau
    (@set_val XT U) (real_total_integrand (fun x => pairing (g x)
      (@current_test_value R h2 n U hU m phi x))) hInclusion _).2 hImage.
  apply: (measure_integral_graph_equivalent _ hPull) => x a.
  rewrite precompose_total_integrand_graph.
  change (partial_function_graph (real_total_integrand (fun t : UT =>
      pairing (xi t) (@current_test_value R h2 n U hU m phi (set_val t)))) x a <->
    partial_function_graph (real_total_integrand (fun t : UT =>
      @MultivectorDual.evaluation R X m (xi t)
        (@current_test_value R h2 n U hU m phi (set_val t)))) x a).
  by rewrite !real_total_integrand_graph MultivectorDual.laws.
Qed.
End CarriedLoneTrace.
