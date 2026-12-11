(** Giusti (2003), §10.4, equation (10.61), pp. 369–370.
    Assemble the scalar compact tests into a genuine smooth vector
    test and identify the entries of its actual gradient. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates FieldCoordinateExpansion FieldCoordinateFunctional EuclideanCoordinateHom
  SphereIntegralParametric InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP NormDifferentialLocal NormDifferentialFiniteCalculus
  NormRegularity NormRegularityOperations NormRegularityBilinear NormRegularityFiniteSum
  Distributions SmoothTestSpaces SmoothTestEvaluation SmoothCompactSet SmoothFunctionSupport EuclideanCoordinateMetric EuclideanDistributionMeasureContext
  DistributionIteratedDerivative SymmetricMonomialTuples CurrentMapDifferential
  EllipticSystemForms EllipticTestExtension.
From GT2001 Require Import SobolevFirstOrderTest SobolevTraceGradientApproximation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVectorTestAssembly.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation e := (@coordinate_basis R m).
Local Notation ej := (@coordinate_basis R k).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation derive := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation word i := (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)).
Variable theta : 'I_k -> DT.

Definition giusti_10_61_assemble_vector_test (x : X) : Y := [ffun j => tv (theta j) x].
Local Notation phi := giusti_10_61_assemble_vector_test.
Local Notation d := (@current_map_differential R m k setT phi).

Theorem giusti_10_61_assemble_vector_test_compact : is_elliptic_system_test U phi.
Proof.
have hEq : phi = fun x => \sum_(j < k) tv (theta j) x*:ej j.
  apply: funext=> x.
  by rewrite -[LHS]field_coordinate_expansion; apply: eq_bigr=> j _; rewrite /phi ffunE.
split.
- move=> l; rewrite hEq.
  apply: (@norm_class_finite_sum R X Y NX NY GX GY U [the finType of 'I_k] _ l hU)=> j.
  apply: (@norm_class_scalar_product R X Y NX NY GX GY U (tv (theta j)) (fun _ => ej j) l).
  - exact: (@smooth_test_value_smooth R X R^o NX NS GX GS U DS ev hS (theta j) l).
  exact: (@norm_class_constant R X Y NX NY GX GY U (ej j) l hU).
have hEach j := @smooth_test_support_bound R X R^o NX NS GX GS U DS ev hS (theta j).
have [K hK] := choice hEach.
pose C := \bigcup_(j in [set` (@predT 'I_k)]) (smooth_compact_carrier (K j) : set E).
exists C; split.
- rewrite /C bigcup_pred; apply: bigsetU_compact=> j _.
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m))
    (smooth_compact_is_compact (K j)).
  change (@compact E ((fun x : X => x) @` (smooth_compact_carrier (K j) : set XT))) in h.
  by rewrite image_id in h.
split.
- move=> x [j _ hx]; exact: (@smooth_compact_in_domain R X NX GX U (K j) x hx).
move=> x hx; apply/ffunP=> j.
rewrite /phi !ffunE.
apply: ((smooth_function_compact_support_iff hS (K j)
  (smooth_test_inclusion hS (theta j))).1 (hK j) x).
move=> hj.
by apply: hx; exists j.
Qed.

Theorem giusti_10_61_assembled_gradient_entry x i j : U x -> d x (e i) j = tv (derive (word i) (theta j)) x.
Proof.
move=> hx.
pose pj := @field_coordinate_functional R k j.
have hP : norm_bounded_linear NY NS pj.
  exists 1; split; first exact: ler01.
  move=> w; change (`|w j| <= 1*NY w).
  by rewrite mul1r; exact: euclidean_coordinate_norm_bound.
have hClass := (@elliptic_test_whole_extension R m k U phi giusti_10_61_assemble_vector_test_compact).1.
have hDiff := @current_map_differential_actual R m k setT phi hClass x Logic.I.
have hRestr := @norm_differential_restrict R X Y NX NY setT U phi x (d x)
  (fun _ _ => Logic.I) (@hU x hx) hDiff.
have hCoord := @norm_differential_postcompose R X Y R^o NX NY NS GX U phi x (d x) pj hRestr hP.
have eVal : (fun y => pj (phi y)) = tv (theta j).
  by apply: funext=> y; rewrite /pj /field_coordinate_functional /phi /= ffunE.
rewrite eVal in hCoord.
have := @gt_7_22_first_test_derivative R m U hU (theta j) i x (hom_comp pj (d x)) hx hCoord.
by rewrite hom_compE /pj.
Qed.
End DirichletVectorTestAssembly.
