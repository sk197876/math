(** Federer (1969), 4.1.31, p. 390:
    the positive local multiplicity acts
    on the actual current representation.
    Reuse the already proved weak-density
    and signed integral scaling laws. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms CurrentDomain CurrentSpaces CurrentCoefficientNorms
  CurrentIntegrationCriterion CurrentWeakDensityScale
  DistributionIntegrationRepresentationUP DistributionVariationDomain
  CurrentMultivectorDual MultivectorDualSealed
  SmoothFunctionSpaceUP SmoothTestEvaluation
  MeasureUP MeasureSubsetIntegral MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic RealSubsetFiniteScale.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_nonzero_scaled_integration_representation]:
    scale the original representing field
    and every original test action by
    the same nonzero real number,
    as used for the constant r
    in 4.1.31, p. 390.
    No finiteness of total mass enters. *)
Theorem current_nonzero_scaled_integration_representation
    (R : realType) (h2 : (1 + 1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (gamma : set (current_domain R n U) -> \bar R)
    (g : current_domain R n U -> exterior_power (R_n R n) m)
    (P : @current_space R h2 n U hU m) (c : R) :
  c != 0 ->
  @is_current_integration_representation R h2 n m U hU P gamma g ->
  @is_current_integration_representation R h2 n m U hU (c*:P) gamma
    (fun x => c*:g x).
Proof.
move=> hC hP.
pose UT := current_domain R n U.
pose VN := @current_vector_mass R h2 n m.
pose hVN := @current_vector_mass_real_norm R h2 n m.
have hGamma := distribution_representation_measure hP.
constructor.
- exact: distribution_representation_measure hP.
- exact: distribution_representation_radon hP.
- exact: (@current_weak_density_scale_measurable R h2 n m UT gamma hGamma g c
    (distribution_representation_weak_measurable hP)).
- move=> K hK.
  have [b hB] := distribution_representation_compact_norm hP hK.
  exists (`|c| * b).
  apply: (@real_subset_integral_multiply_finite_scale R UT gamma hGamma K
    (fun x => VN (c*:g x)) (fun x => VN (g x)) b `|c|).
  - by rewrite normr_eq0.
  - move=> x _; exact: real_seminorm_scale hVN.1 c (g x).
  - exact hB.
- move=> phi.
  pose X := R_n R n.
  pose Y := A_m X R^o m.
  pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
  pose hE := @current_smooth_space_laws R h2 n U hU m.
  pose values := @distribution_domain_values R (real_norm_metric_space hNX) U Y
    (@current_test_space R h2 n U hU m) (smooth_test_values_hom hE).
  pose ed := @MultivectorDual.evaluation R X m.
  have hI := @real_total_integral_scale R UT gamma hGamma
    (fun x => ed (g x) (values phi x))
    (@current_value R h2 n U hU m P phi) c
    (distribution_representation_action hP phi).
  have hEqual : (fun x => ed (c*:g x) (values phi x)) =
      (fun x => c * ed (g x) (values phi x)).
    apply: funext=> x; by rewrite linearZ hom_scaleE.
  rewrite hEqual linearZ hom_scaleE; exact hI.
Qed.
