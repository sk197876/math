(** MK2, Lemma 6.11, p. 18, (4). The gradient map on the
    distribution test space takes values in the measurable
    Hilbert fields of Menne (2013), Theorem 3.2. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanHorizontalDimension InnerMetric InnerNorm InnerNormTopologyAdapters
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP FiniteCoordinates
  CurrentMapDifferential EllipticSystemForms EllipticWeakEquation EllipticTestExtension EllipticL2
  Distributions SmoothTestSpaces SmoothFunctionDerivativesUP SmoothTestEvaluation
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  ModuleQuotient SubspaceCarrier TotalMeasurableFunctionSpace MeasurableNormedFunctionUP
  FiniteNormMetricPolish SeparableTargetNormedMeasurability
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasureIntegralUP PartialFunctionBasic MeasurableFunctionUP MeasurableAlmostModification.
From MK2 Require Import EllipticActionContinuity EnergyTestGradient.
From MK2 Require Import DirichletLaplaceTransfer.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletTestGradientEmbedding.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation HN := (real_norm_metric_space GH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable U : set T.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Local Notation E := (@distribution_smooth_space R X Y NX NY GX GY U hU).
Local Notation ev := (@distribution_smooth_value R X Y NX NY GX GY U hU).
Local Notation hE := (@distribution_smooth_laws R X Y NX NY GX GY U hU).
Local Notation D := (@distribution_smooth_derivatives R X Y NX NY GX GY U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X Y NX NY GX GY U hU).
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation Z j := (@ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ze j := (@ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation op1 := (@continuous_multilinear_one_evaluation R X Y (Z 1%N)
  NX NY (ze 1%N) (ZN 1%N) (hZ 1%N)).
Local Notation grad theta x := (op1 (D 1%N x (smooth_test_inclusion hE theta))).
Local Notation A := (@total_measurable_normed_subspace R T H NH GH mu hm).
Local Notation F := (GRing.Lmodule.clone R (T -> HN) _).
Local Notation Grad := (subspace_space A).
Local Notation Dphi phi := (@current_map_differential R m k setT (tv phi)).
Local Notation value := (@subspace_val R F A).

Lemma mk2_6_11_test_gradient_global (phi : DT) x : grad phi x=Dphi phi x.
Proof.
have hT := @mk2_6_11_elliptic_system_test_of_distribution_test R m k U hU phi.
case: (pselect (U x))=> hx.
- rewrite (@elliptic_test_restricted_gradient R m k U (tv phi) hT).1 //.
  exact: mk2_6_2_test_gradient_value.
rewrite (smooth_derivative_outside hD 1%N (smooth_test_inclusion hE phi) hx) linear0.
symmetry; exact: (@elliptic_test_restricted_gradient R m k U (tv phi) hT).2 x hx.
Qed.

Local Definition mk2_6_11_test_gradient_field (phi : DT) : F := fun x => grad phi x.
Local Lemma mk2_6_11_test_gradient_field_linear : linear mk2_6_11_test_gradient_field.
Proof.
move=> c phi psi; apply: funext=> x.
change (grad (c*:phi+psi) x = c*:grad phi x+grad psi x).
by rewrite !linearP.
Qed.

Local Lemma mk2_6_11_test_gradient_field_measurable phi : A (mk2_6_11_test_gradient_field phi).
Proof.
have [hM _] := @mk2_6_16_smooth_test_gradient_l2 R m k U hU phi.
have hM0 : is_measure_measurable_function mu (partial_function_total
    (Dphi phi : T -> inner_metric_space hH)).
  apply: (@measurable_function_almost_equal R T (inner_metric_space hH) mu hm _ _ hM).
  have hOn := @measure_restrict_almost_everywhere_set R T Leb (@euclidean_lebesgue_is_measure R m) U.
  have hT := @mk2_6_11_elliptic_system_test_of_distribution_test R m k U hU phi.
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hOn)=> x hx.
  exists (Dphi phi x); split=> //.
  symmetry; exact: (@elliptic_test_restricted_gradient R m k U (tv phi) hT).1 x hx.
have h := @elliptic_inner_norm_measurable R T mu H (@euclidean_hom_inner_product R m k) hH _ hm hM0.
have e : mk2_6_11_test_gradient_field phi = (Dphi phi : T -> HN).
  by apply: funext=> x; exact: mk2_6_11_test_gradient_global.
change (is_measurable_normed_function mu (partial_function_total (mk2_6_11_test_gradient_field phi : T -> HN))).
rewrite e.
have [u hu] := @euclidean_hom_ordinal_basis_exists R m k.
have [C [hC hCd]] := @finite_norm_metric_separable R H NH GH (m*k)%N u hu.
exact: (@separable_target_measurable_normed R T H NH GH C mu hm _ hC hCd h).
Qed.

Definition mk2_6_11_test_gradient_map : Hom DT Grad :=
  hom_of_linear (@linear_comp R DT F Grad (@subspace_retraction R F A)
    (hom_as_linear (@HomMap R DT F mk2_6_11_test_gradient_field (introT (asboolP _) mk2_6_11_test_gradient_field_linear)))).

Lemma mk2_6_11_test_gradient_mapE (phi : DT) x : value (mk2_6_11_test_gradient_map phi) x=Dphi phi x.
Proof.
have h := @subspace_retraction_on R F A _ (mk2_6_11_test_gradient_field_measurable phi).
change (value (mk2_6_11_test_gradient_map phi)=mk2_6_11_test_gradient_field phi) in h.
rewrite h.
exact: mk2_6_11_test_gradient_global.
Qed.
End DirichletTestGradientEmbedding.
