(** Federer (1969), 4.1.28, p. 386:
    Restrict a summed density to a measurable
    carrier outside which it vanishes almost everywhere. The original
    open-U current and every test are
    retained; no ambient current representation is
    assumed in this restriction adapter. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingPairing CurrentCoefficientNorms CurrentVectorCompleteness
  CurrentSpaces CurrentOpenTotalDensityArithmetic PartialLoneRestrictedMeasure
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourcePostcomposition
  PartialZeroExtension PartialZeroExtensionLaws MeasureUP MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureLpMembershipUP MeasureIntegralUP
  MeasureIntegralAlmostEquality RestrictedIntegralIdentity SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_total_density_carrier_action]:
    the actual summed total field gives
    the original partial-density action on its
    finite carrier, 4.1.28, p. 386.
    Almost-everywhere vanishing off the carrier
    suffices; no total pointwise support assertion
    about the L1 representative is imposed. *)
Theorem current_total_density_carrier_action (R : realType) (h2 : (1+1:R)!=0) n m
    (mu : set (R_n R n) -> \bar R) (hMu : is_measure mu)
    (W : set (R_n R n)) (hW : measure_measurable mu W)
    (g : R_n R n -> exterior_power (R_n R n) m)
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU m) :
  is_measure_lp_function mu 1%R
    (partial_function_total (fun x =>
      (g x : real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)))) ->
  measure_almost_everywhere mu [set x | ~W x -> g x=0] ->
  @current_open_total_density_action R h2 n m U hU mu g T ->
  is_measure_lp_function (measure_restrict mu W) 1%R
    (partial_function_total (fun x =>
      (g x : real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)))) /\
  forall phi : @current_test_space R h2 n U hU m,
    is_measure_integral (measure_restrict mu W)
      (partial_function_source_postcompose
        (partial_function_total (fun x =>
          (g x : real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))))
        (fun x v => ((pairing v (@current_test_value R h2 n U hU m phi x))%:E : extended_real_line R)))
      (@current_value R h2 n U hU m T phi)%:E.
Proof.
move=> hLp hOff hAction.
pose eta := partial_function_total (fun x =>
  (g x : real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))).
split.
- exact: (@partial_lone_restricted_measure R (R_n R n) (exterior_power (R_n R n) m)
    (@current_vector_mass R h2 n m) (@current_vector_mass_real_norm R h2 n m)
    mu hMu W eta (@current_multivector_mass_separable R h2 n m) hW hLp).
- move=> phi.
  pose F := partial_function_source_postcompose eta (fun x v =>
    ((pairing v (@current_test_value R h2 n U hU m phi x))%:E : extended_real_line R)).
  apply: (@restricted_integral_zero_extension_iff R (R_n R n) mu hMu W F _ hW).2.
  apply: (measure_integral_almost_equal hMu (hAction phi)).
  apply: (measure_almost_everywhere_mono hMu _ hOff)=> x hX.
  exists (pairing (g x) (@current_test_value R h2 n U hU m phi x))%:E.
  split; first by apply/real_total_integrand_graph.
  apply/partial_function_zero_extension_graph; case: (pselect (W x))=> hWX.
  - left; split; first exact: hWX; exists (g x); by split.
  - right; split; first exact: hWX.
    by rewrite (hX hWX) (bil0l (@pairing_bilinear R (R_n R n) R^o m)).
Qed.
