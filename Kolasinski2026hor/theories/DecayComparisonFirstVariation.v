(** MK2, proof of Lemma 9.13. The Euler--Lagrange integral
    of a vertical variation is the first variation of the
    comparison graph by Menne (2012), 2.6 with Q = 1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness HomInner RealNormUP NormDifferentialUP
  EuclideanSubmanifoldUP TangentConeUP RectifiableSetUP
  EuclideanRectangularAdjoint ParametricAreaIntegrand NonparametricAreaIntegrand
  EuclideanLebesgueDimensions HausdorffMeasure EuclideanJacobianMeasurable LipschitzUP
  MeasureUP MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness SummableRealFunctionUP PartialFunctionUP PartialZeroExtension.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardOrthogonalProjectors
  AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds AllardFirstVariation AllardFirstVariationFunctional
  AllardSubmanifoldFirstVariation.
From Menne2012 Require Import GraphVariationWeightedTrace.
From Simon1983 Require Import ChartAreaPullback.
From MK2 Require Import AreaIntegrand AreaIntegrandGraph.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonFirstVariation.
Variables (R : realType) (k l n : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation J := (@mk2_7_2_area_integrand R k l).
Local Notation adj := euclidean_rectangular_adjoint.
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation abs := (fun t : R^o => `|t|).

Variables (A : set (X k)) (w : X k -> X n) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (D : X k -> Hom (E k) (E l)) (S : X n -> Hom (E n) (E n)).
Variables (F : X k -> Hom (Hom (E k) (E l)) R^o).
Variable hHom : Hom (E k) (E l) -> R.
Local Notation M := (w @` A).
Local Notation B := (@coordinate_basisP R n).
Local Notation j x := (adj p + hom_comp (adj q) (D x)).
Local Notation div Dg := (fun z : X n => hom_inner (IP n) (IP n) B (Dg z) (S z)).

Theorem mk2_9_13_comparison_first_variation
    (g : E n -> E n) (Dg : E n -> Hom (E n) (E n)) (Dh : X k -> Hom (E k) (E l)) :
  (k <= n)%N -> @is_euclidean_submanifold R n k 1 M ->
  @is_locally_rectifiable_set R n k M -> is_measure_m_rectifiable H k M -> measure_measurable H M ->
  is_metric_lipschitz setT w -> measure_measurable L A ->
  (forall x, A x -> p (w x) = x) ->
  (forall x, A x -> partial_function_graph (extended_euclidean_jacobian w) x (J (D x))%:E) ->
  cancel (adj p) p -> cancel (adj q) q -> (forall y, p (adj q y) = 0) ->
  (forall z, M z -> is_orthogonal_projector (IP n) B k (S z) /\
    forall v, (exists u, S z u = v) <-> norm_tangent_cone (N n) M z v) ->
  (forall x v, A x -> ((exists u, S (w x) u = v) <-> exists y, (j x) y = v)) ->
  is_first_variation_test_field setT g Dg ->
  (forall x, A x -> Dg (w x) = hom_comp (adj q) (hom_comp (Dh x) p)) ->
  is_real_norm hHom ->
  (forall x, A x -> has_norm_differential hHom abs setT J (D x) (F x)) ->
  is_measure_subset_integral L A (real_total_integrand (fun x => F x (Dh x))) 0%E ->
  first_variation (@set_varifold R n k M) Dg = 0 /\
  is_measure_subset_integral H M (real_total_integrand (div Dg)) 0%E.
Proof.
move=> dim manifold locally_rect rectifiable measurable_M lipschitz measurable_A section jacobian
  pp qq pq projection range_J test derivative norm_Hom df equation.
have actual := @allard_submanifold_first_variation_integral R n k M S g Dg
  dim manifold locally_rect rectifiable measurable_M projection test.
have weighted x : A x -> div Dg (w x)*J (D x) = F x (Dh x).
  move=> Ax; have graph_x : M (w x) by exists x.
  have [is_S _] := projection _ graph_x.
  pose Sz := projection_grassmann_of is_S.
  have fixed v : (set_val Sz : Hom (E n) (E n)) v = v <-> exists y, (j x) y = v.
    apply: iff_trans (range_J x v Ax).
    split; first by move=> eq; exists v.
    by move=> [u eq]; rewrite -eq (orthogonal_projector_idempotent is_S u).
  have df_area : has_norm_differential hHom abs setT
      (nonparametric_integrand (@parametric_area_integrand R (k+l) k) (0:E (k+l))) (D x) (F x).
    have same : nonparametric_integrand (@parametric_area_integrand R (k+l) k) (0:E (k+l)) = J.
      by apply: funext=> f; exact: mk2_7_3_area_nonparametric.
    by rewrite same; exact: (df x Ax).
  have formula := @menne2012_2_6_graph_variation_integrand R k l n p q (D x) (Dh x) Dg
    (w x, Sz) hHom (F x) pp qq pq fixed (derivative x Ax) norm_Hom df_area.
  rewrite (mk2_7_3_area_nonparametric (0:E (k+l))) in formula.
  change (J (D x) * div Dg (w x) = F x (Dh x)) in formula.
  by rewrite mulrC; exact: formula.
have injective_chart x y : A x -> A y -> w x = w y -> x = y.
  by move=> Ax Ay eq; rewrite -(section x Ax) -(section y Ay) eq.
have pulled : is_measure_subset_integral L A
    (real_total_integrand (fun x => div Dg (w x)*J (D x))) 0%E.
  apply: (@measure_integral_graph_equivalent R (X k) L _ _ 0%E _ equation)=> x y.
  case: (pselect (A x))=> Ax.
  - by rewrite !(partial_function_zero_extension_on _ _ _ Ax) !real_total_integrand_graph weighted.
  - by rewrite !partial_function_zero_extension_off.
have zero := (@simon_7_1_chart_area_pullback R k n w A (fun x => J (D x)) (div Dg) 0%E
  lipschitz measurable_A injective_chart jacobian).2 pulled.
split; last exact: zero.
exact: EFin_inj (measure_integral_unique actual zero).
Qed.

End DecayComparisonFirstVariation.
