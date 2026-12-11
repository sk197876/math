(** Federer (1969), 4.1.31(2), p.390:
    recover the original relative-manifold Hausdorff
    integral from its ambient zero extension.
    This reverses the injective image integral
    and restricted-integral transports already used
    for the orientation action. No mass or
    Hausdorff finiteness premise is added. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import TopologicalBorel
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  AlternatingForms AlternatingPairing PairingLinear CurrentCoefficientNorms
  CurrentSpaces CurrentEvaluation SubmanifoldOrientationCurrentUP
  CurrentRectifiableSourceUP EuclideanSubmanifoldUP SubmanifoldBorel
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP
  MeasureUP MeasureRestriction MeasurePushforward OpenSubspaceMeasure
  SubspaceBorelRegularMeasure InjectivePushforwardIntegral CovariantMeasureImage
  PartialFunctionBasic PartialFunctionPrecomposition MeasureIntegralUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP
  RestrictedIntegralIdentity RealSubsetIntegralGraph.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_source_orientation_action]:
    exact on-carrier values and zero off-carrier
    identify the actual original oriented integral.
    The supplied current need only satisfy its
    full-Hausdorff all-test action.
    See Federer 4.1.31(2), p. 390. *)
Theorem current_rectifiable_source_orientation_action
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (A : set (R_n R n))
    (eta : set_type (A : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (g : R_n R n->exterior_power (R_n R n) m)
    (T : @current_space R h2 n U hU m) :
  @is_euclidean_submanifold R n m 1%N A ->
  (forall a,g (set_val a)=eta a) ->
  (forall x,~A x->g x=0) ->
  @is_current_rectifiable_source R h2 n m U hU g T ->
  @is_submanifold_orientation_current R h2 n m U hU A eta T.
Proof.
move=> hA hOn hOff hT phi.
pose X := R_n R n.
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose AT := [the topologicalType of set_type (A : set XT)].
pose H := @hausdorff_measure R XT m.
have hH := @hausdorff_measure_is_measure R XT m.
have hBR := @hausdorff_measure_borel_regular R XT m.
have hBorel : @borel_set XT A :=
  (inner_own_norm_borel_iff (@euclidean_inner_productP R n) A).1
    (@euclidean_submanifold_borel R n m 1%N A hA).
have hMeas := borel_regular_borel_measurable hH hBR hBorel.
pose source := @open_subspace_measure R XT A H.
have hSource := @subspace_image_measure_laws R XT A H hH.
pose f := fun x=>pairing (g x) (@current_test_value R h2 n U hU m phi x).
pose r := @current_value R h2 n U hU m T phi.
have hMeasures : H=@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m.
  apply: funext=> E; exact: inner_own_norm_hausdorff.
have hTotal : is_measure_integral H (real_total_integrand f) r%:E.
  rewrite hMeasures; exact: hT phi.
have hOffF (x : X) (hx : ~A x) : f x=0.
  by rewrite /f (@hOff x hx) -pairing_leftE linear0.
have hZero := (@real_subset_integral_total R X H A f f r%:E
  (fun _ _=>erefl _) hOffF).2 hTotal.
have hRestricted := (@restricted_integral_zero_extension_iff R X H hH A
  (real_total_integrand f) r%:E hMeas).2 hZero.
have hInjective : injective (@set_val X A) by move=> a b h; exact: val_inj h.
have hPushed : is_measure_integral
    (@measure_pushforward R AT X (@set_val X A) source)
    (real_total_integrand f) r%:E.
  rewrite open_subspace_measure_pushforward; exact: hRestricted.
have hPre := (@injective_pushforward_integral_iff R AT X source hSource
  (@set_val X A) (real_total_integrand f) hInjective r%:E).2 hPushed.
apply: (measure_integral_graph_equivalent _ hPre)=> a q.
rewrite precompose_total_integrand_graph !real_total_integrand_graph.
change ((pairing (g (set_val a)) (@current_test_value R h2 n U hU m phi (set_val a)))%:E = q <->
  (pairing (eta a) (@current_test_value R h2 n U hU m phi (set_val a)))%:E = q).
by rewrite (hOn a).
Qed.
