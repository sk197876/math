(** Federer (1969), 4.1.28(4), p. 385:
    the original partial summable Hausdorff density
    admits a total representative with the same
    current action. Reuse the extension theorem
    of 2.3.2, p. 73, and the
    almost-equality rules of 2.4.12, pp. 86–87.
    The original partial function is retained;
    no value on its undefined set is asserted. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentCoefficientNorms CurrentSpaces
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionUP
  PartialFunctionSourcePostcomposition MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableNormedBasic MeasureLpMembershipUP MeasureLpAlmostEquality
  MeasureIntegralUP MeasureIntegralAlmostEquality SummableRealFunctionUP ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section PartialDensityRepresentative.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation DT := (@current_test_space R h2 n U hU m).
Local Notation ev := (@current_test_value R h2 n U hU m).
Local Notation action := (@current_value R h2 n U hU m).
Variable gamma : set X -> \bar R.
Hypothesis hGamma : is_measure gamma.
Variable eta : partial_function X (real_norm_metric_space hVN).
Variable T : C.

(** Source for [current_partial_density_total_representative]:
    the original summable partial density in
    4.1.28(4), p. 385, may be used
    in the preceding total-density variation theorem
    through a representative. Every original test
    integral and every value on the original
    domain is preserved, without a Radon assumption. *)
Theorem current_partial_density_total_representative :
  is_measure_lp_function gamma 1%R eta ->
  (forall phi : DT, is_measure_integral gamma
    (partial_function_source_postcompose eta
      (fun x v => ((pairing v (ev phi x))%:E : extended_real_line R)))
    (action T phi)%:E) ->
  exists g : X -> real_norm_metric_space hVN,
    is_partial_function_total_extension eta g /\
    is_measure_lp_function gamma 1%R (partial_function_total g) /\
    forall phi : DT, is_measure_integral gamma
      (real_total_integrand (fun x => pairing (g x) (ev phi x)))
      (action T phi)%:E.
Proof.
move=> hLp hAction.
have [g [hExtension [hAlmost hMeas]]] :=
  @measurable_normed_total_representative R X V VN hVN gamma hGamma eta hLp.2.1.
have hGLp := @measure_lp_function_almost_equal R X V VN hVN gamma hGamma
  1%R eta (partial_function_total g) hLp hAlmost.
exists g; split; first exact: hExtension.
split; first exact: hGLp.
move=> phi.
apply: (@measure_integral_almost_equal R X gamma hGamma _ _ _ (hAction phi)).
apply: (@measure_almost_everywhere_mono R X gamma hGamma _ _ _
  (measurable_function_domain hLp.2.1.1)) => x [v hV].
exists (pairing v (ev phi x))%:E; split.
- exists v; by split.
- rewrite real_total_integrand_graph (@hExtension x v hV).
  reflexivity.
Qed.
End PartialDensityRepresentative.
