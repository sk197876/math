(** Federer (1969), 4.1.31(1), p. 389:
    the original oriented Hausdorff integral
    agrees with the ambient zero-extended
    density action on every original test.
    Use the injective image-integral theorem
    of 2.4.18, p. 90, without
    any properness or global mass premise. *)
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

(** Source for [submanifold_orientation_current_ambient_action]:
    the current denoted (H^m restricted
    to B) wedge zeta in 4.1.31(1),
    p. 389, is unchanged by zero
    extension of its coefficient field.
    This conclusion concerns every current
    with the independent original action. *)
Theorem submanifold_orientation_current_ambient_action
    (R : realType) (h2 : (1+1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (g : R_n R n -> exterior_power (R_n R n) m)
    (T : @current_space R h2 n U hU m) :
  @is_euclidean_submanifold R n m 1 B ->
  (forall b, g (set_val b) = zeta b) ->
  (forall x, ~B x -> g x = 0) ->
  @is_submanifold_orientation_current R h2 n m U hU B zeta T ->
  @is_current_rectifiable_source R h2 n m U hU g T.
Proof.
move=> hB hOn hOff hT phi.
pose X := R_n R n.
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose BT := [the topologicalType of set_type (B : set XT)].
pose H := @hausdorff_measure R XT m.
have hH := @hausdorff_measure_is_measure R XT m.
have hBR := @hausdorff_measure_borel_regular R XT m.
have hBorel : @borel_set XT B :=
  (inner_own_norm_borel_iff (@euclidean_inner_productP R n) B).1
    (@euclidean_submanifold_borel R n m 1 B hB).
have hBMeas := borel_regular_borel_measurable hH hBR hBorel.
pose source := @open_subspace_measure R XT B H.
have hSource := @subspace_image_measure_laws R XT B H hH.
pose f := fun x => pairing (g x) (@current_test_value R h2 n U hU m phi x).
pose r := @current_value R h2 n U hU m T phi.
have hPre : is_measure_integral source
    (partial_function_precompose (@set_val X B) (real_total_integrand f)) r%:E.
  apply: (measure_integral_graph_equivalent _ (hT phi))=> b q.
  rewrite precompose_total_integrand_graph !real_total_integrand_graph.
  change ((pairing (zeta b) (@current_test_value R h2 n U hU m phi (set_val b)))%:E = q <->
    (pairing (g (set_val b)) (@current_test_value R h2 n U hU m phi (set_val b)))%:E = q).
  by rewrite (hOn b).
have hInjective : injective (@set_val X B) by move=> a b h; exact: val_inj h.
have hAmbient := (@injective_pushforward_integral_iff R BT X source hSource
  (@set_val X B) (real_total_integrand f) hInjective r%:E).1 hPre.
rewrite open_subspace_measure_pushforward in hAmbient.
have hZero := (@restricted_integral_zero_extension_iff R X H hH B
  (real_total_integrand f) r%:E hBMeas).1 hAmbient.
have hTotal : is_measure_integral H (real_total_integrand f) r%:E.
  have hOutside x : ~ B x -> f x = 0.
    move=> hNot; rewrite /f (hOff x hNot).
    by rewrite -pairing_leftE linear0.
  exact: (@real_subset_integral_total R X H B f f r%:E
    (fun x (_ : B x) => erefl (f x)) hOutside).1 hZero.
have hMeasures : H = @hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m.
  apply: funext=> A; exact: inner_own_norm_hausdorff.
by rewrite -hMeasures.
Qed.
