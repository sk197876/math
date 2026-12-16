(** MK2, proof of Lemma 9.13. Simon's chart argument for
    the tangential part of an ambient test in the comparison
    graph chart. Its coordinate field is the base projection
    of the restricted tangent field. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness HomInner RealNormUP NormRegularity
  NormRegularityOperations NormRegularityLinearMaps NormDifferentialUP NormDifferentialChain NormDifferentialLocal
  NormDifferentialLinear ProductInnerDifferential NormFiniteLinearBound NormOpenDomainLaws NormClassOneUP NormHigherCurveDerivativeUP
  EuclideanHomOperator EuclideanRectangularAdjoint EuclideanJacobianMeasurable
  EuclideanLebesgueDimensions HausdorffMeasure LipschitzUP TangentConeUP
  SmoothCompactSet MeasureUP MeasureSubsetIntegral SummableRealFunctionUP PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardFirstVariation.
From Simon1983 Require Import ChartTangentDifferential WeightedChartDivergenceIntegral.
From MK2 Require Import AreaIntegrand DecayComparisonTangentTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonTangentIntegration.
Variables (R : realType) (k l n : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation Phi := (@mk2_7_2_area_integrand R k l).
Local Notation adj := euclidean_rectangular_adjoint.
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation HH := (Hom (E k) (E l)).
Local Notation B := (@coordinate_basisP R n).

Variables (A : set (X k)) (w : X k -> X n) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (D : E k -> HH) (S : E n -> Hom (E n) (E n)).
Variable K : smooth_compact_set (hN k) setT.
Local Notation C := (smooth_compact_carrier K).
Local Notation U := (p @^-1` A).
Local Notation M := (w @` A).
Local Notation J x := (adj p + hom_comp (adj q) (D x)).
Local Notation area x := (Phi (D x)).

Theorem mk2_9_13_comparison_tangent_integral (g : E n -> E n) (Dg : E n -> Hom (E n) (E n))
    (D2 : E k -> Hom (E k) (Hom (E k) (E n))) (B2 : E k -> Hom (E k) HH)
    (DN : HH -> R) (F : E k -> Hom HH R^o) (Da : E k -> Hom (E k) R^o) :
  is_metric_lipschitz setT w -> measure_measurable L A ->
  (forall x, A x -> p (w x) = x) -> C `<=` A ->
  (forall x, A x -> partial_function_graph (extended_euclidean_jacobian w) x (area x)%:E) ->
  cancel (adj p) p -> cancel (adj q) q -> (forall y, p (adj q y) = 0) ->
  (forall z, M z -> is_orthogonal_projector (IP n) B k (S z)) ->
  (forall x v, A x -> (S (w x) v = v <-> exists y, (J x) y = v)) ->
  (forall x, A x -> S (w x) (g (w x)) = g (w x)) ->
  (forall x, A x -> ~ C x -> g (w x) = 0) ->
  norm_class_all_orders (hN k) (hN n) A w -> norm_class_all_orders (hN n) (hN n) U g ->
  norm_class_all_orders (hN k) hAbs A (fun x => area x) ->
  (forall x, A x -> has_norm_differential (N k) (N n) A w x (J x)) ->
  (forall z, U z -> has_norm_differential (N n) (N n) U g z (Dg z)) ->
  (forall x, A x -> has_norm_differential (N k) (@euclidean_operator_norm R k n)
    A (fun y => J y) x (D2 x)) ->
  (forall x u v, A x -> D2 x u v = adj q (B2 x u v)) ->
  (forall x u v, A x -> D2 x u v = D2 x v u) ->
  is_real_norm DN ->
  (forall x, A x -> has_norm_differential DN abs setT Phi (D x) (F x)) ->
  (forall x, A x -> has_norm_differential (N k) abs A (fun y => area y) x (Da x)) ->
  (forall x u, A x -> Da x u = F x (B2 x u)) ->
  is_measure_subset_integral H M
    (real_total_integrand (fun z => hom_inner (IP n) (IP n) B (Dg z) (S z))) 0%E.
Proof.
move=> lipschitz measurable section C_A jacobian pp qq pq projection range_J tangent off_C
  smooth_w smooth_g smooth_area diff_w diff_g diff_J second symmetric norm_D diff_Phi diff_area chain_area.
pose u x := p (g (w x)).
pose Du x := hom_comp p (hom_comp (Dg (w x)) (J x)).
have maps x : A x -> U (w x).
  by move=> Ax; change (A (p (w x))); rewrite section.
have pJ x : cancel (J x) p.
  by move=> v; rewrite hom_addE hom_compE (linD (hom_linear p)) pp pq addr0.
have coordinates x : A x -> g (w x) = (J x) (u x).
  move=> Ax; have [v value] := (range_J x _ Ax).1 (tangent x Ax).
  by rewrite /u -value pJ.
have bounded_p := @norm_finite_linear_bounded R (E n) (E k) (N n) (N k)
  (hN n) (hN k) n _ B p.
have smooth_p j : norm_class (hN n) (hN k) setT p j.
  exact: (@norm_class_linear R (E n) (E k) (N n) (N k) (hN n) (hN k)
    setT p j (fun z _ => norm_full_domain_interior (N n) z) bounded_p).
have smooth_u j : norm_class (hN k) (hN k) A u j.
  apply: (@norm_class_compose_on R (E k) (E n) (E k) (N k) (N n) (N k)
    (hN k) (hN n) (hN k) A setT (fun x => g (w x)) p j (fun _ _ => I) _ (smooth_p j)).
  exact: (@norm_class_compose_on R (E k) (E n) (E n) (N k) (N n) (N n)
    (hN k) (hN n) (hN n) A U w g j maps (smooth_w j) (smooth_g j)).
have diff_u x : A x -> has_norm_differential (N k) (N k) A u x (Du x).
  move=> Ax.
  have dgw := @norm_differential_compose_on R (E k) (E n) (E n) (N k) (N n) (N n)
    (hN k) (hN n) (hN n) A U w g x (J x) (Dg (w x)) maps (diff_w x Ax) (diff_g _ (maps x Ax)).
  have dp := @norm_differential_linear R (E n) (E k) (N n) (N k) (hN n) (hN k)
    setT (g (w x)) p (norm_full_domain_interior (N n) _) bounded_p.
  exact: (@norm_differential_compose_on R (E k) (E n) (E k) (N k) (N n) (N k)
    (hN k) (hN n) (hN k) A setT _ p x _ p (fun _ _ => I) dgw dp).
have injective_chart x y : A x -> A y -> w x = w y -> x = y.
  by move=> Ax Ay eq; rewrite -(section x Ax) -(section y Ay) eq.
apply: (@simon_7_6_weighted_chart_divergence_integral R k n w A (fun x => area x)
  u Da Du K (fun z => hom_inner (IP n) (IP n) B (Dg z) (S z))
  lipschitz measurable injective_chart jacobian C_A smooth_area smooth_u _ diff_area diff_u).
- by move=> x Ax outside; rewrite /u (off_C x Ax outside) (lin0 (hom_linear p)).
- move=> x Ax; have graph_x : M (w x) by exists x.
  pose Sz := projection_grassmann_of (projection _ graph_x).
  have derivative v : Dg (w x) ((J x) v) = (J x) (Du x v) + adj q (B2 x (u x) v).
    have actual := @simon_7_1_tangent_field_chart_differential R k n A U w (fun y => J y)
      g u x (D2 x) (Dg (w x)) (Du x) maps coordinates (diff_w x Ax) (diff_J x Ax)
      (diff_g _ (maps x Ax)) (diff_u x Ax) (fun v' w' => symmetric x v' w' Ax) v.
    by rewrite (second x (u x) v Ax) in actual.
  exact: (@mk2_9_13_comparison_tangent_trace R k l n p q (D x) (B2 x (u x)) Dg (Du x)
    (w x, Sz) DN (F x) (u x) (Da x) pp qq pq (fun v => range_J x v Ax)
    derivative norm_D (diff_Phi x Ax) (chain_area x (u x) Ax)).
Qed.

End DecayComparisonTangentIntegration.
