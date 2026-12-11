(** Federer (1969), 4.1.31, p. 391:
    the Hausdorff density action on an
    ambient manifold section is the original
    oriented integral on its relative
    point type. Use the preceding
    injective measure-image integral theorem,
    retaining the same partial integral
    graph and actual current values. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentCoefficientNorms
  CurrentSpaces CurrentOpenDensityActionUP SubmanifoldOrientationCurrentUP
  HausdorffMeasure MeasureUP MeasureRestriction MeasurePushforward
  OpenSubspaceMeasure SubspaceBorelRegularMeasure InjectivePushforwardIntegral CovariantMeasureImage
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  PartialFunctionPrecomposition PartialFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_restricted_density_action_iff]:
    the actual face-current density in
    the Gauss–Green computation is precisely
    its original oriented Hausdorff action,
    4.1.31, p. 391. Values of
    the ambient field outside the section
    are immaterial because the measure
    is restricted to that section.
    No mass, finiteness, regularity or
    current-representation premise is added. *)
Theorem submanifold_restricted_density_action_iff
    (R : realType) (h2 : (1+1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (A : set (R_n R n))
    (eta : set_type (A : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (g : R_n R n -> exterior_power (R_n R n) m)
    (T : @current_space R h2 n U hU m)
    (hOn : forall a, g (set_val a) = eta a) :
  @is_submanifold_orientation_current R h2 n m U hU A eta T <->
  @is_open_current_density_action R h2 n m U hU
    (measure_restrict (@hausdorff_measure R (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) m) A) g T.
Proof.
pose X := R_n R n.
pose XT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)).
pose AT := [the topologicalType of set_type (A : set XT)].
pose H := @hausdorff_measure R XT m.
pose tau := @open_subspace_measure R XT A H.
have hTau := @subspace_image_measure_laws R XT A H
  (@hausdorff_measure_is_measure R XT m).
have hInjective : injective (@set_val X A) by move=>a b h; exact: val_inj h.
split.
- move=>hT phi.
  pose f := real_total_integrand (fun x=>pairing (g x)
    (@current_test_value R h2 n U hU m phi x)).
  have hPre : is_measure_integral tau
      (partial_function_precompose (@set_val X A) f)
      (@current_value R h2 n U hU m T phi)%:E.
    apply: (measure_integral_graph_equivalent _ (hT phi))=>a q.
    rewrite /f precompose_total_integrand_graph !real_total_integrand_graph.
    change ((pairing (eta a) (@current_test_value R h2 n U hU m phi (set_val a)))%:E = q <->
      (pairing (g (set_val a)) (@current_test_value R h2 n U hU m phi (set_val a)))%:E = q).
    by rewrite (hOn a).
  have hPushed := (@injective_pushforward_integral_iff R AT X tau hTau
    (@set_val X A) f hInjective
    (@current_value R h2 n U hU m T phi)%:E).1 hPre.
  rewrite open_subspace_measure_pushforward in hPushed.
  exact hPushed.
- move=>hT phi.
  pose f := real_total_integrand (fun x=>pairing (g x)
    (@current_test_value R h2 n U hU m phi x)).
  have hPushed : is_measure_integral
      (@measure_pushforward R AT X (@set_val X A) tau) f
      (@current_value R h2 n U hU m T phi)%:E.
    rewrite open_subspace_measure_pushforward; exact: hT phi.
  have hPre := (@injective_pushforward_integral_iff R AT X tau hTau
    (@set_val X A) f hInjective
    (@current_value R h2 n U hU m T phi)%:E).2 hPushed.
  apply: (measure_integral_graph_equivalent _ hPre)=>a q.
  rewrite /f precompose_total_integrand_graph !real_total_integrand_graph.
  change ((pairing (g (set_val a)) (@current_test_value R h2 n U hU m phi (set_val a)))%:E = q <->
    (pairing (eta a) (@current_test_value R h2 n U hU m phi (set_val a)))%:E = q).
  by rewrite (hOn a).
Qed.
