(** MK2, proof of Lemma 9.13. The Euler–Lagrange equation
    furnished by 7.6 tests the comparison solution against
    scalar tests in each vertical coordinate. Restriction
    to the smaller base ball preserves the integral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric EuclideanClosedSupportTubeNorm
  NormRegularity NormRegularityOperations NormRegularityBilinear NormOpenDomainLaws
  NormDifferentialUP NormDifferentialLinear NormDifferentialScalarProduct NormHigherCurveDerivativeUP
  CurrentMapDifferential NormClassOneDirectionalField SmoothCompactSet EllipticSystemForms
  EuclideanLebesgueDimensions MeasureUP MeasureSubsetIntegral MeasureIntegralUP
  SummableRealFunctionUP RealSubsetIntegralGraph.
From Allard Require Import AllardHomInnerProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySolutionAreaTests.
Variables (R : realType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E k) (E l)).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation L := (@euclidean_lebesgue_measure R k).
Variables (A B : set (X k)) (F : X k -> Hom H R^o).
Variable K : smooth_compact_set (hN k) setT.
Local Notation C := (smooth_compact_carrier K).

Theorem mk2_9_13_comparison_scalar_area_test (theta : E k -> R^o)
    (Dtheta : E k -> Hom (E k) R^o) (v : E l) :
  (forall x, B x -> norm_domain_interior (N k) B x) -> C `<=` A -> A `<=` B ->
  norm_class_all_orders (hN k) hAbs setT theta ->
  (forall x, has_norm_differential (N k) abs setT theta x (Dtheta x)) ->
  (forall x, ~ C x -> theta x = 0) ->
  (forall g, is_elliptic_system_test B g -> is_measure_integral L
    (real_total_integrand (fun x => F x (current_map_differential setT g x))) 0%E) ->
  is_measure_subset_integral L A
    (real_total_integrand (fun x => F x (rank_one_map (Dtheta x) v))) 0%E.
Proof.
move=> interior_B C_A A_B smooth_theta diff_theta off_C equation.
pose g (x : E k) := (theta x : R) *: v.
have smooth j : norm_class (hN k) (hN l) setT g j.
  apply: (@norm_class_scalar_product R (E k) (E l) (N k) (N l) (hN k) (hN l) setT
    theta (fun _ => v) j (smooth_theta j)).
  by apply: norm_class_constant=> x _; exact: norm_full_domain_interior.
have derivative x : current_map_differential setT g x = rank_one_map (Dtheta x) v.
  apply: current_map_differential_unique.
  have const := @norm_differential_constant R (E k) (E l) (N k) (N l) (hN k) (hN l) setT x v
    (norm_full_domain_interior (N k) x).
  have prod := @norm_differential_scalar_product R (E k) (E l) (N k) (N l) (hN k) (hN l) setT
    theta (fun _ => v) x (Dtheta x) 0 (diff_theta x) const.
  have formula : scalar_vector_product_linear_term (theta x) v (Dtheta x) 0 = rank_one_map (Dtheta x) v.
    rewrite /scalar_vector_product_linear_term scaler0 addr0.
    by apply: hom_ext=> h; rewrite hom_compE rank_one_mapE.
  by rewrite -formula.
have test : is_elliptic_system_test B g.
  split.
  - move=> j; exact: (norm_class_open_restriction (fun _ _ => I) interior_B (smooth j)).
  - exists C; split.
    + exact: (inner_norm_compact_topology_iff (IP k) C).2 (smooth_compact_is_compact K).
    + split; first exact: subset_trans C_A A_B.
      by move=> x outside; rewrite /g (off_C x outside) scale0r.
have off_Dtheta := @norm_differential_zero_off_compact R (E k) R^o (N k) abs (hN k) hAbs
  K theta Dtheta off_C diff_theta.
pose integrand (x : X k) := F x (rank_one_map (Dtheta x) v).
have off_A x : ~ A x -> integrand x = 0.
  move=> outside; have not_C : ~ C x by move=> Cx; exact: outside (C_A x Cx).
  have rank_zero : rank_one_map (Dtheta x) v = 0.
    by apply: hom_ext=> h; rewrite rank_one_mapE (off_Dtheta x not_C) !hom_zeroE scale0r.
  by rewrite /integrand rank_zero (lin0 (hom_linear (F x))).
apply: (@real_subset_integral_total R (X k) L A integrand integrand 0%E
  (fun _ _ => erefl _) off_A).2.
have equality : (fun x : X k => F x (current_map_differential setT g x)) = integrand.
  by apply: funext=> x; rewrite derivative.
by rewrite -equality; exact: equation g test.
Qed.

End DecaySolutionAreaTests.
