(** MK2, Lemma 9.13, eq:dc:minimal. After pulling the graph
    integral back to the base, each component of the projected
    mean curvature times the graph Jacobian has zero action
    on smooth scalar tests. Continuity then gives pointwise zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealMetricBackground NormDifferentialUP RealNormUP Distributions
  EuclideanLebesgueDimensions MeasureSubsetIntegral RealSubsetIntegralGraph
  MeasureIntegralUP SummableRealFunctionUP LatticeL1ApproximationLaws EllipticScalarDistributionUnique.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonWeakCurvature.
Variables (R : realType) (k l : nat).
Local Notation hP := (@euclidean_inner_productP R k).
Local Notation X := (inner_metric_space hP).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation S := (real_line_metric R).
Local Notation L := (@euclidean_lebesgue_measure R k).
Variable A : set X.
Hypothesis hA : forall x, A x -> norm_domain_interior N A x.
Local Notation Test := (@distribution_test_space R (R_n R k) R^o _ _ hN hAbs A hA).
Local Notation value := (@distribution_test_value R (R_n R k) R^o _ _ hN hAbs A hA).

Theorem mk2_9_13_weak_vertical_curvature_zero (J : X -> S) (H : X -> R_n R l) :
  (forall x, A x -> 0 < J x) ->
  (forall i (x : X), A x -> (fun y : X => (J y * H y i : S)) @ nbhs x --> (J x * H x i : S)) ->
  (forall i (psi : Test), is_measure_subset_integral L A
    (real_total_integrand (fun x => (J x * H x i) * value psi x)) 0%E) ->
  forall x, A x -> H x = 0.
Proof.
move=> positive continuous_density integral x Ax.
apply/ffunP=> i.
have zero_density := @elliptic_continuous_scalar_test_values_unique R k A hA
  (fun y : X => (J y * H y i : S)) (fun _ => (0:S)) (continuous_density i).
have density_zero : J x * H x i = 0.
  apply: zero_density=> //.
  - move=> y _; exact: cvg_cst.
  - move=> psi; exists 0; split; first exact: integral.
    have zero_function : (fun y : X => (0:R) * value psi y) = (fun _ => 0).
      by apply: funext=> y; rewrite mul0r.
    rewrite zero_function.
    apply: (@real_subset_integral_total R X L A (fun _ => 0) (fun _ => 0) 0%E
      (fun _ _ => erefl _) (fun _ _ => erefl _)).2.
    exact: real_total_zero_integral (euclidean_lebesgue_is_measure R k).
rewrite ffunE.
have J_ne : J x != 0 := lt0r_neq0 (positive x Ax).
exact (mulfI J_ne (etrans density_zero (esym (mulr0 (J x))))).
Qed.

End DecayComparisonWeakCurvature.
