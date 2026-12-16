(** MK2, proof of Lemma 9.13. On the bounded comparison
    chart, Menne's first variation and Simon's divergence
    formula give the scalar weak tests of the vertical
    mean curvature. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearMaps FiniteCoordinates InnerProductUP InnerMetric InnerNorm HilbertFormCompactness HomInner RealNormUP NormMetric
  NormRegularity NormRegularityOperations NormDifferentialUP NormDifferentialLocal NormClassOneUP
  NormOpenDomainLaws NormFiniteLinearBound NormBoundedLinearTopology NormMetricScaleContinuity
  EuclideanSubmanifoldUP TangentConeUP EuclideanHomOperator EuclideanHomInnerCharts
  EuclideanRectangularAdjoint AdjointUP EuclideanJacobianMeasurable LipschitzUP CoveringFamilyUP
  EuclideanLebesgueDimensions EuclideanClosedSupportTubeNorm HausdorffMeasure MeasureUP MeasureSubsetIntegral SummableRealFunctionUP
  PartialFunctionUP InnerNormTopologyAdapters Distributions SmoothCompactSet RealMetricBackground.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardFirstVariation
  AllardFiniteTangentProjector AllardFiniteMeanCurvature AllardZeroSetTangencyOpen.
From Simon1983 Require Import TangentialNormalDivergence.
From MK2 Require Import AreaIntegrand DecayComparisonTestData DecayComparisonAmbientTest
  DecayComparisonRectifiability DecayComparisonProjectorData DecayComparisonMeanCurvatureData
  DecayComparisonSplitField DecayComparisonFirstVariation DecayComparisonTangentIntegration
  DecayComparisonVerticalTests.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonMinimalGraph.
Variables (R : realType) (k l n : nat).
Local Notation E d := (R_n R d).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation XN d := (real_norm_metric_space (hN d)).
Local Notation Phi := (@mk2_7_2_area_integrand R k l).
Local Notation adj := euclidean_rectangular_adjoint.
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation HH d := (Hom (E k) (E d)).
Local Notation B := (@coordinate_basisP R n).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation hH := (inner_norm_real_norm (@euclidean_hom_inner_productP R k l)).
Local Notation tau := (@allard_finite_tangent_projector R n k).
Variables (A : set (X k)) (w : X k -> X n) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (D : E k -> HH l) (D2 : E k -> Hom (E k) (HH n)) (B2 : E k -> Hom (E k) (HH l)).
Variables (F : E k -> Hom (HH l) R^o) (Da : E k -> Hom (E k) R^o).
Local Notation U := (p @^-1` A).
Local Notation M := (w @` A).
Local Notation J x := (adj p + hom_comp (adj q) (D x)).
Local Notation area x := (Phi (D x)).
Hypothesis hA : forall x, A x -> norm_domain_interior (N k) A x.
Local Notation Test := (@distribution_test_space R (E k) R^o _ _ (hN k) hAbs A hA).
Local Notation value := (@distribution_test_value R (E k) R^o _ _ (hN k) hAbs A hA).

Theorem mk2_9_13_comparison_graph_minimal (a : E n) :
  (k <= n)%N -> M a -> @is_euclidean_submanifold R n k 1 M -> @is_euclidean_submanifold R n k 2 M ->
  open A -> metric_set_bounded A -> is_metric_lipschitz setT w -> measure_measurable L A ->
  (forall x, A x -> p (w x) = x) ->
  cancel (adj p) p -> cancel (adj q) q -> (forall y, p (adj q y) = 0) ->
  (forall z, z = adj p (p z)+adj q (q z)) ->
  norm_class_all_orders (hN k) (hN n) A w ->
  (forall x, A x -> has_norm_differential (N k) (N n) A w x (J x)) ->
  (forall x, A x -> partial_function_graph (extended_euclidean_jacobian w) x (area x)%:E) ->
  (forall x, A x -> 0 < area x) ->
  norm_class_all_orders (hN k) hAbs A (fun x => area x) ->
  (forall x, A x -> has_norm_differential (N k) (@euclidean_operator_norm R k n)
    A (fun y => J y) x (D2 x)) ->
  (forall x u v, A x -> D2 x u v = adj q (B2 x u v)) ->
  (forall x u v, A x -> D2 x u v = D2 x v u) ->
  (forall x, A x -> has_norm_differential NH abs setT Phi (D x) (F x)) ->
  (forall x, A x -> has_norm_differential (N k) abs A (fun y => area y) x (Da x)) ->
  (forall x u, A x -> Da x u = F x (B2 x u)) ->
  (forall (K : smooth_compact_set (hN k) setT) (psi : E k -> R^o) (Dpsi : E k -> Hom (E k) R^o) v,
    smooth_compact_carrier K `<=` A ->
    (forall x, ~ smooth_compact_carrier K x -> psi x = 0) ->
    norm_class_all_orders (hN k) hAbs setT psi ->
    (forall x, has_norm_differential (N k) abs setT psi x (Dpsi x)) ->
    is_measure_subset_integral L A
      (real_total_integrand (fun x => F x (rank_one_map (Dpsi x) v))) 0%E) ->
  forall z, M z -> @allard_is_finite_mean_curvature R n k M z 0.
Proof.
move=> dim Ma manifold1 manifold open_A bounded_A lipschitz measurable section pp qq pq split_coord
  smooth_w diff_w jacobian positive smooth_area diff_J second symmetric diff_F diff_area chain_area equation.
have [measurable_M rectifiable locally_rect] :=
  @mk2_9_13_comparison_graph_rectifiable R k n A w open_A bounded_A lipschitz.
have [S [smooth_S agrees projector fixed]] :=
  @mk2_9_13_comparison_projector_data R k n A w p (fun x => J x) a Ma manifold smooth_w section diff_w.
have [H [mean continuous_H]] :=
  @mk2_9_13_comparison_mean_curvature_data R k l n A w p q S (fun x => area x)
    manifold smooth_w smooth_S agrees section (smooth_area 0%N).
have range_J x v : A x -> ((exists y, S (w x) y = v) <-> exists y, (J x) y = v).
  move=> Ax; have graph_x : M (w x) by exists x.
  apply: iff_trans (fixed x v Ax).
  split; last by move=> sv; exists v.
  by move=> [y eq]; rewrite -eq (orthogonal_projector_idempotent (projector _ graph_x).1 y).
have maps x : A x -> U (w x).
  by move=> Ax; change (A (p (w x))); rewrite section.
have M_U z : M z -> U z by move=> [x Ax <-]; exact: maps.
have bounded_p := @norm_finite_linear_bounded R (E n) (E k) (N n) (N k)
  (hN n) (hN k) n _ B p.
have cont_p : continuous (p : X n -> X k).
  have [c [nonnegative bound]] := bounded_p.
  apply: (@metric_fixed_lipschitz_continuous R (X n) (X k) p c nonnegative)=> x y.
  by rewrite !inner_metric_distanceE -(linB (hom_linear p)); exact: bound.
have open_U : open (U : set (X n)) := (continuousP (p : X n -> X k)).1 cont_p A open_A.
have interior_U z : U z -> norm_domain_interior (N n) U z.
  exact: (open_norm_domain_interior open_U).
have [c [_ [c0 bound]]] := lipschitz.
have cont_w : continuous w.
  exact: (@metric_fixed_lipschitz_continuous R (X k) (X n) w c c0 (fun x y => bound x y I I)).
have curvature_zero z : M z -> H z = 0.
  apply: (@mk2_9_13_comparison_curvature_zero_of_variation R k l n A w p q (adj q)
    (fun x => area x) H hA (adj p) D lipschitz measurable section jacobian positive _ split_coord _ mean continuous_H).
  - move=> v ambient; rewrite !hom_as_linearE.
    by rewrite (inner_symmetric (IP n) (adj q v)) euclidean_rectangular_adjoint_pairing (inner_symmetric (IP l)).
  - move=> x Ax y; have graph_x : M (w x) by exists x.
    apply: ((projector _ graph_x).2 _).1.
    apply: (range_J x _ Ax).2.
    by exists y; rewrite hom_addE hom_compE.
  - clear z; move=> j theta.
    have [K [Dtheta [K_A off_K smooth_theta diff_theta]]] :=
      @mk2_9_13_comparison_scalar_test_data R k A hA theta.
    pose v := @coordinate_basis R l j.
    have compact_K := (inner_norm_compact_topology_iff (IP k) (smooth_compact_carrier K)).2
      (smooth_compact_is_compact K).
    have compact_image := continuous_compact (continuous_subspaceT cont_w) compact_K.
    have [g [Dg [C [[compact_C C_U] off_C test_g graph_g]]]] :=
      @mk2_9_13_comparison_vertical_ambient_field R k n w p A K (value theta) Dtheta (adj q v)
        open_U compact_image K_A section smooth_theta diff_theta off_K.
    have variation : is_measure_subset_integral (@hausdorff_measure R (X n) k) M
        (real_total_integrand (fun z => hom_inner (IP n) (IP n) B (Dg z) (S z))) 0%E.
      have derivative x : A x -> Dg (w x) = hom_comp (adj q)
          (hom_comp (rank_one_map (Dtheta x) v) p).
        move=> Ax; rewrite (graph_g x Ax).2.
        by apply: hom_ext=> y; rewrite !hom_compE !rank_one_mapE (linZ (hom_linear (adj q))).
      exact: ((@mk2_9_13_comparison_first_variation R k l n A w p q D S F NH g Dg
        (fun x => rank_one_map (Dtheta x) v) dim manifold1 locally_rect rectifiable measurable_M
        lipschitz measurable section jacobian pp qq pq projector range_J test_g derivative hH diff_F
        (equation K _ Dtheta v K_A off_K smooth_theta diff_theta)).2).
    have smooth_g j' : norm_class (hN n) (hN n) U g j'.
      exact: (norm_class_open_restriction (fun _ _ => I) interior_U (first_variation_test_smooth test_g j')).
    pose gt z := S z (g z).
    pose gn z := g z-gt z.
    have [smooth_gt smooth_gn tangent_gt normal_gn zero_parts] :=
      @mk2_9_13_comparison_split_field R n k U M S g smooth_S smooth_g
        (fun z Mz _ => projector z Mz).
    have [Dt diff_gt] := (norm_class_firstP (hN n) (hN n) U gt).1 (smooth_gt 1%N).
    have [Dn diff_gn] := (norm_class_firstP (hN n) (hN n) U gn).1 (smooth_gn 1%N).
    have C_A : p @` C `<=` A by move=> _ [z Cz <-]; exact: C_U z Cz.
    have compact_PC : @compact (XN k) (p @` C).
      apply: (inner_norm_compact_topology_iff (IP k) _).1.
      exact: continuous_compact (continuous_subspaceT cont_p) compact_C.
    pose K1 := @Build_smooth_compact_set R (E k) (N k) (hN k) setT (p @` C)
      (subsetT (p @` C)) compact_PC.
    have fixed_tangent x : A x -> S (w x) (gt (w x)) = gt (w x).
      move=> Ax; have graph_x : M (w x) by exists x.
      exact: (orthogonal_projector_idempotent (projector _ graph_x).1 (g (w x))).
    have off_K1 x : A x -> ~ smooth_compact_carrier K1 x -> gt (w x) = 0.
      move=> Ax outside.
      suffices zero : g (w x) = 0 by exact: (zero_parts _ zero).1.
      apply: off_C=> inside; apply: outside.
      by exists (w x); last exact: section.
    have tangential := @mk2_9_13_comparison_tangent_integral R k l n A w p q D S K1 gt Dt
      D2 B2 NH F Da lipschitz measurable section C_A jacobian pp qq pq
      (fun z Mz => (projector z Mz).1) fixed fixed_tangent off_K1 smooth_w smooth_gt smooth_area
      diff_w (fun z Uz => norm_class_one_differential diff_gt Uz) diff_J second symmetric hH diff_F diff_area chain_area.
    exists (fun z => hom_inner (IP n) (IP n) B (Dg z) (S z)),
      (fun z => hom_inner (IP n) (IP n) B (Dt z) (S z)); split=> //.
    move=> z Mz; have Uz := M_U z Mz.
    have diff_g := @norm_differential_restrict R (E n) (E n) (N n) (N n) setT U g z (Dg z)
      (fun _ _ => I) (interior_U z Uz)
      (norm_class_one_differential (first_variation_test_differential test_g) Logic.I).
    have split_value y : U y -> g y = gt y+gn y.
      by move=> _; rewrite /gn addrC subrK.
    have formula := @simon_7_6_tangential_divergence_split R n k M U z (H z) g gt gn
      (Dg z) (Dt z) (Dn z) manifold Mz (mean z Mz) split_value (tangent_gt z Mz Uz)
      normal_gn diff_g (norm_class_one_differential diff_gt Uz) (norm_class_one_differential diff_gn Uz).
    rewrite (agrees z Mz).
    have [x Ax eq_z] := Mz.
    subst z.
    rewrite (graph_g x Ax).1 in formula.
    by rewrite (section x Ax) (linZ (hom_linear (adj q))); exact: formula.
by move=> z Mz; rewrite -(curvature_zero z Mz); exact: mean.
Qed.

End DecayComparisonMinimalGraph.
