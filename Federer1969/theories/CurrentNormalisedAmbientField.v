(** Federer (1969), 4.1.28, p. 386:
    use the actual orienting field in
    (5) to (4). The original
    normalized density is extended by
    the preceding zero-extension operation only
    inside this existence proof. Its
    measurable field, integral action and
    original partial-orientation agreement are retained. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  AlternatingForms AlternatingPairing CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentOrientationSealed
  CurrentOrientationAlmost CurrentDensityNormMeasurable CurrentMultivectorDual MultivectorDualSealed
  OpenFamilyTopologyMathcomp
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CompactContinuousVectorZeroExtension OpenSubspaceWeakDualExtension
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  MeasurableFunctionUP MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurePushforward
  MeasureIntegralUP MeasureIntegralGraphEquivalence InjectivePushforwardIntegral
  CovariantMeasureImage SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section NormalisedAmbientField.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation V:=(exterior_power X m).
Local Notation VN:=( @current_vector_mass R h2 n m).
Local Notation hVN:=( @current_vector_mass_real_norm R h2 n m).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).
Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation Gamma:=( @CurrentOpenAmbientVariation.value R h2 n m U hU T hT).
Local Notation mu:=( @NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation O:=( @CurrentOrientation.value R h2 n m U hU T hT).
Local Notation DT:=( @current_test_space R h2 n U hU m).
Local Notation ev:=( @current_test_value R h2 n U hU m).

(** Source for [current_normalised_ambient_field]: the
    actual partial orientation and integral
    representation used in (5) implies
    (4), 4.1.28, p. 386.
    No compact support, finite mass,
    simplicity or orientation extension is
    an additional input to this
    original normalized-field adapter. *)
Theorem current_normalised_ambient_field:
  exists d:X->V,
    is_measure_measurable_function Gamma
      (partial_function_total (fun x=>(d x:real_norm_metric_space hVN))) /\
    (forall phi:DT,is_measure_integral Gamma
      (real_total_integrand (fun x=>pairing (d x) (ev phi x)))
      (@current_value R h2 n U hU m T phi)%:E) /\
    measure_almost_everywhere Gamma [set x|
      exists u:UT,set_val u=x /\ partial_function_graph O u (d x) /\ VN (d x) = 1].
Proof.
pose k:=@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT.
pose hRepresentation:=@NormalisedCurrent.laws R h2 n m U hU T hT.
pose hBase:=normalised_distribution_representation_laws hRepresentation.
pose hMu:=distribution_representation_measure hBase.
pose d:=@compact_vector_open_extension R XT U V k.
have hGamma:=@current_open_ambient_variation_measure R h2 n m U hU T hT.
have hImage:=@current_open_ambient_variation_actual R h2 n m U hU T hT.
have hWeak:is_measure_measurable_function Gamma
    (partial_function_total (fun x=>(d x:open_family_topological_space
      (@current_multivector_weak_laws R n m).1))).
  rewrite hImage.
  exact:(@subspace_weak_dual_zero_extension_measurable R XT U
    (A_m X R^o m) V (@MultivectorDual.evaluation R X m) k
    (@current_multivector_weak_opens R n m) (@current_multivector_weak_laws R n m)
    mu (distribution_representation_weak_measurable hBase)).
have hMeas:=@current_density_mass_topology_measurable R h2 n m XT
  Gamma hGamma d hWeak.
have hAction phi:is_measure_integral Gamma
    (real_total_integrand (fun x=>pairing (d x) (ev phi x)))
    (@current_value R h2 n U hU m T phi)%:E.
  have hOriginal:=distribution_representation_action hBase phi.
  change (is_measure_integral mu (real_total_integrand (fun u:UT=>
    @MultivectorDual.evaluation R X m (k u) (ev phi (set_val u))))
    (@current_value R h2 n U hU m T phi)%:E) in hOriginal.
  have hPull:is_measure_integral mu
      (partial_function_precompose (@set_val XT U)
        (real_total_integrand (fun x=>pairing (d x) (ev phi x))))
      (@current_value R h2 n U hU m T phi)%:E.
    apply:(measure_integral_graph_equivalent _ hOriginal)=>u z.
    rewrite precompose_total_integrand_graph !real_total_integrand_graph.
    by rewrite /comp /d compact_vector_open_extension_value MultivectorDual.laws.
  have hInjective:injective (@set_val XT U) by move=>u v;exact:val_inj.
  rewrite hImage.
  exact:(@injective_pushforward_integral_iff R UT XT mu hMu (@set_val XT U)
    (real_total_integrand (fun x=>pairing (d x) (ev phi x))) hInjective _).1 hPull.
have hOriginalGood:=measure_almost_everywhere_and hMu
  (@current_orientation_normalised_agreement R h2 n m U hU T hT)
  (normalised_distribution_density_unit_norm hRepresentation).
have hGood:measure_almost_everywhere Gamma [set x|
    exists u:UT,set_val u=x /\ partial_function_graph O u (d x) /\ VN (d x) = 1].
  rewrite hImage /measure_almost_everywhere /measure_pushforward.
  apply:(measure_null_subset hMu _ hOriginalGood)=>u hNot [hGraph hNorm].
  apply:hNot;exists u;split;first reflexivity.
  by rewrite /d compact_vector_open_extension_value;split.
exists d;split;first exact:hMeas.
by split.
Qed.
End NormalisedAmbientField.
