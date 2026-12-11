(** Federer (1969), 4.1.31(1), p. 389:
    the original Hausdorff integral over B
    is the exact original-U density action.
    Twice use the injective image-integral
    theorem of 2.4.18, p. 90,
    for actual relative point types. No
    properness of B's inclusion is required. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentCoefficientNorms
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  DistributionIntegrationRepresentationUP MultivectorDualSealed
  MeasureUP MeasureRestriction MeasurePushforward HausdorffMeasure
  OpenSubspaceMeasure SubspaceBorelRegularMeasure InjectivePushforwardIntegral CovariantMeasureImage
  PartialFunctionUP PartialFunctionPrecomposition MeasureIntegralUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP
  SubmanifoldOrientationCurrentUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section OrientationCurrentTransport.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Local Notation UT := (current_domain R n U).
Local Notation H := (@hausdorff_measure R XT m).
Local Notation gamma := (measure_restrict H B).
Local Notation tau := (@open_subspace_measure R XT U gamma).
Local Notation source := (@open_subspace_measure R XT B H).

(** Source for [submanifold_orientation_current_transport]:
    the original (H^m restricted to B)
    wedge zeta action in 4.1.31(1),
    p. 389, and oriented-integral notation
    on p. 391. The auxiliary ambient
    extension may have arbitrary values away
    from B; only its exact original
    field values enter the current. *)
Theorem submanifold_orientation_current_transport
    (zeta : BT -> VT) (g : X -> V)
    (T : @current_space R h2 n U hU m) :
  B `<=` U -> (forall b : BT, g (set_val b) = zeta b) ->
  @is_current_integration_representation R h2 n m U hU T tau
    (fun x : UT => g (set_val x)) ->
  @is_submanifold_orientation_current R h2 n m U hU B zeta T.
Proof.
move=> hBU hOn hRep phi.
have hH := @hausdorff_measure_is_measure R XT m.
have hGamma := measure_restrict_is_measure hH B.
have hTau : is_measure tau := @subspace_image_measure_laws R XT U gamma hGamma.
have hSource : is_measure source := @subspace_image_measure_laws R XT B H hH.
have hUInjective : injective (@set_val X U) by move=> a b h; exact: val_inj h.
have hBInjective : injective (@set_val X B) by move=> a b h; exact: val_inj h.
have hPushU : measure_pushforward (@set_val X U) tau = gamma.
  transitivity (measure_restrict gamma U);
    first exact: (@open_subspace_measure_pushforward R XT U gamma).
  apply: funext => A.
  rewrite /measure_restrict; congr H; apply/seteqP; split=> x.
  - by move=> [hB [_ hA]]; split.
  - move=> [hB hA]; split; first exact hB.
    split; last exact hA; exact: hBU x hB.
pose f (x : X) : R :=
  pairing (g x) (@current_test_value R h2 n U hU m phi x).
pose r := @current_value R h2 n U hU m T phi.
have hOriginal := distribution_representation_action hRep phi.
have hPairIntegral : is_measure_integral tau
    (real_total_integrand (fun x : UT => f (set_val x))) r%:E.
  have hEqual : (fun x : UT => @MultivectorDual.evaluation R X m
      (g (set_val x)) (@current_test_value R h2 n U hU m phi (set_val x))) =
      (fun x : UT => f (set_val x)).
    apply: funext => x; exact: MultivectorDual.laws.
  change (is_measure_integral tau
    (real_total_integrand (fun x : UT => @MultivectorDual.evaluation R X m
      (g (set_val x)) (@current_test_value R h2 n U hU m phi (set_val x)))) r%:E)
    in hOriginal.
  by rewrite hEqual in hOriginal.
have hPreIntegral : is_measure_integral tau
    (partial_function_precompose (@set_val X U) (real_total_integrand f)) r%:E.
  apply: (measure_integral_graph_equivalent _ hPairIntegral) => x z.
  by rewrite precompose_total_integrand_graph real_total_integrand_graph.
have hAmbient := (@injective_pushforward_integral_iff R UT X tau hTau
  (@set_val X U) (real_total_integrand f) hUInjective r%:E).1 hPreIntegral.
rewrite hPushU in hAmbient.
have hBImage : is_measure_integral (measure_pushforward (@set_val X B) source)
    (real_total_integrand f) r%:E.
  rewrite (@open_subspace_measure_pushforward R XT B H); exact hAmbient.
have hBIntegral := (@injective_pushforward_integral_iff R BT X source hSource
  (@set_val X B) (real_total_integrand f) hBInjective r%:E).2 hBImage.
apply: (measure_integral_graph_equivalent _ hBIntegral) => b z.
rewrite precompose_total_integrand_graph !real_total_integrand_graph.
change ((pairing (g (set_val b)) (@current_test_value R h2 n U hU m phi (set_val b)))%:E = z <->
  (pairing (zeta b) (@current_test_value R h2 n U hU m phi (set_val b)))%:E = z).
by rewrite (hOn b).
Qed.
End OrientationCurrentTransport.
