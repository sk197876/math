(** Federer (1969), 4.1.28, p. 385:
    keep the original partial full-fibre density
    when replacing ambient H^m by its restriction
    to the actual image carrier. Exact zero
    extension preserves all original open-U tests. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology MeasureRestriction
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingPairing CurrentCoefficientNorms
  CurrentVectorCompleteness CurrentSpaces CurrentOpenRestriction CurrentDensityAction
  CurrentOpenTotalDensityArithmetic PartialLoneRestrictedMeasure
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourcePostcomposition
  PartialFunctionExtensionUP PartialZeroExtension PartialZeroExtensionLaws
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureLpMembershipUP
  MeasureIntegralUP MeasureIntegralAlmostEquality SummableRealFunctionUP
  RestrictedIntegralIdentity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [partial_current_carrier_action]: the actual
    area density stays partial and graph preserving
    on its original domain in 4.1.28, p. 385.
    No total differential or default fibre value
    enters the resulting representation. *)
Theorem partial_current_carrier_action (R : realType) (h2 : (1+1:R)!=0) n m
    (mu : set (R_n R n) -> \bar R) (hMu : is_measure mu)
    (W : set (R_n R n)) (hW : measure_measurable mu W)
    (eta : partial_function (R_n R n)
      (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)))
    (w : R_n R n -> exterior_power (R_n R n) m)
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (Q : @current_space R h2 n (fun _ => True)
      (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R n)) x) m) :
  is_measure_lp_function mu 1%R eta ->
  is_partial_function_total_extension eta w ->
  measure_almost_everywhere mu [set x | exists v,
    partial_function_graph eta x v /\ (~W x -> v=0)] ->
  @is_current_density_action R h2 n m mu w Q ->
  is_measure_lp_function (measure_restrict mu W) 1%R eta /\
  forall phi : @current_test_space R h2 n U hU m,
    is_measure_integral (measure_restrict mu W)
      (partial_function_source_postcompose eta (fun x v =>
        ((pairing v (@current_test_value R h2 n U hU m phi x))%:E : extended_real_line R)))
      (@current_value R h2 n U hU m
        (@current_open_restriction R h2 n m U (fun _ => True) hU
          (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R n)) x)
          (fun _ _ => Logic.I) Q) phi)%:E.
Proof.
move=> hEta hExtension hOff hAction.
split.
- exact: (@partial_lone_restricted_measure R (R_n R n) (exterior_power (R_n R n) m)
    (@current_vector_mass R h2 n m) (@current_vector_mass_real_norm R h2 n m)
    mu hMu W eta (@current_multivector_mass_separable R h2 n m) hW hEta).
- move=> phi.
  have hOpenAction := @current_open_total_density_restriction R h2 n m U hU mu w Q hAction phi.
  apply: (@restricted_integral_zero_extension_iff R (R_n R n) mu hMu W _ _ hW).2.
  apply: (measure_integral_almost_equal hMu hOpenAction).
  apply: (measure_almost_everywhere_mono hMu _ hOff)=> x [v [hV hOutside]].
  exists (pairing (w x) (@current_test_value R h2 n U hU m phi x))%:E.
  split; first by apply/real_total_integrand_graph.
  apply/partial_function_zero_extension_graph.
  case: (pselect (W x))=> hx.
  - left; split; first exact: hx.
    exists v; split; first exact: hV.
    by rewrite (hExtension x v hV).
  - right; split; first exact: hx.
    rewrite (hExtension x v hV) (hOutside hx).
    rewrite (bil0l (@pairing_bilinear R (R_n R n) R^o m)); reflexivity.
Qed.
