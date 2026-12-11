(** Federer (1969), 4.5.8, p. 482, with 4.1.5, p. 350, and 4.1.7,
    p. 357: a linear functional L on D^m(U) with L(phi) <= M(|phi|) for
    a monotone M on K(U)^+ is a current, and this current is
    representable by integration.  This is how Federer's "clearly T is
    a locally normal current" (4.5.8, p. 482) is justified: the bounds
    |T(phi)| <= int ||phi|| d p_# ||S restricted DY_1 ^ ... ^ DY_n ^
    Y_{n+1}|| and the analogous bound for dT have this form.
    Supporting file. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenTopology OpenFamilyTopologyUP OpenFamilyTopologyMathcomp
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness AlternatingForms ContinuousMultilinearSealed
  SmoothFunctionSpaceUP SmoothFunctionDerivativesUP SmoothTestSpaces
  SmoothTestEvaluation SmoothTestTopology ContinuousRealDual
  FunctionLatticeUP CompactSupportFunctionUP DistributionVariationDomain
  DistributionSubspaceTestValues CompactContinuousVectorFields
  DistributionMonotoneGaugeBounds FiniteGaugeDistributionContinuity
  CurrentCoefficientNorms CurrentSpaces CurrentIntegrationCriterion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopBoundedCurrent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N m : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Y := (A_m X R^o m).
Local Notation NY := (@current_form_comass R h2 N m).
Local Notation hNY := (@current_form_comass_real_norm R h2 N m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation E := (@current_smooth_space R h2 N U hU m).
Local Notation ev := (@current_smooth_value R h2 N U hU m).
Local Notation hE := (@current_smooth_space_laws R h2 N U hU m).
Local Notation D := (@current_smooth_derivatives R h2 N U hU m).
Local Notation hD := (@current_smooth_derivative_laws R h2 N U hU m).
Local Notation DT := (@current_test_space R h2 N U hU m).
Local Notation C := (@current_space R h2 N U hU m).
Local Notation action := (@current_value R h2 N U hU m).
Local Notation UT := (set_type (U : set XT)).
Local Notation values := (smooth_test_values_hom hE).
Local Notation dvalues := (@distribution_domain_values R XT U Y DT values).
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R UT)).

(** Source for [normal_top_bounded_current]: a linear functional L on
    D^m(U) with L(phi) <= M(||phi||) for every test form phi, M monotone
    on K(U)^+, is a current representable by integration, Federer
    4.1.5, p. 350 (bounded set, finite variation, continuity) and
    4.1.7, p. 357; used for "clearly T is a locally normal current",
    4.5.8, p. 482.  Supplied proof detail. *)
Lemma normal_top_bounded_current (L : Hom DT R^o) (M : (UT -> R) -> R) :
  (forall f g, Kplus f -> Kplus g -> function_le f g -> M f <= M g) ->
  (forall phi : DT, L phi <= M (fun x => NY (dvalues phi x))) ->
  exists T : C, action T = L /\
    @is_integration_representable_current R h2 N m U hU T.
Proof.
move=> hMon hB.
have hNormTest phi := @compact_continuous_vector_field_norm R UT Y NY hNY
  (dvalues phi)
  (@smooth_test_original_continuous_field R X Y NX NY hNX hNY U E ev hE phi).
have hFin := @original_distribution_test_bounds_finite R UT Y NY hNY DT
  dvalues hNormTest M hMon L hB.
have hC := @finite_gauge_distribution_continuous R N Y NY hNY U hU E ev hE
  D hD L hFin.
have [T hT] := @continuous_real_dual_represents R DT
  (@current_test_opens R h2 N U hU m)
  (smooth_test_final_topology_laws hE hD).1 L hC.
exists T; split; first exact: hT.
apply/current_integration_finite_gauge_criterion.
rewrite /is_locally_finite_current_variation.
have -> : action T = L by exact: hT.
exact: hFin.
Qed.

End NormalTopBoundedCurrent.
