(** MK2, Lemma 9.13. The derivative estimates yield the
    global reach and curvature bounds, and the original
    area equation gives minimality where the cutoff is one.
    The nearest point calculation uses the resulting reach. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal ereal lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  NormRegularity NormRegularityOperations NormRegularityLinearMaps NormClassOneUP
  NormDifferentialUP NormLinearIsometryInverse NormOpenDomainLaws InnerConvex
  NormDifferentialConvexBound NormLinearDomainLaws
  EuclideanSubmanifoldUP EuclideanHomOperator EuclideanHomInnerCharts EuclideanBlockLinearMaps
  OrthogonalMaps EuclideanRectangularAdjoint AdjointUP CurrentMapDifferential
  EllipticSystemForms EuclideanLebesgueDimensions MeasureUP MeasureIntegralUP SummableRealFunctionUP.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From Allard Require Import AllardGrassmann AllardFiniteMeanCurvature.
From MK2 Require Import AreaIntegrand ReachGraphCharts HeightCurvatureBound HeightCylinderGeometry
  DecayComparisonCoordinates DecayComparisonCurvatureIsometry DecayComparisonLocalGraph
  DecayComparisonNearest DecayComparisonSolutionMinimal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonGraphs.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation adj := euclidean_rectangular_adjoint.
Local Notation diff := (@current_map_differential R k l).
Local Notation Phi := (@mk2_7_2_area_integrand R k l).
Local Notation HH := (Hom (E k) (E l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation abs := (fun t : R^o => `|t|).
Variables (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (adj p).
Local Notation i := (adj q).
Variables (T : projection_grassmann R n k) (s : R).
Variables (u v : E k -> E l).
Local Notation A := [set x : E k | N k x < 32*s].
Local Notation B := [set x : E k | N k x < 8*s].
Local Notation w f := (fun x : E k => j x+i (f x)).
Local Notation M := ((w v) @` setT).
Local Notation cyl := (@mk2_closed_cylinder R n k T (0:X n) s s).

Theorem mk2_9_13_comparison_graphs_from_solution
    (D : E k -> HH) (D2 : E k -> Hom (E k) HH)
    (Dphi : HH -> Hom HH R^o) (cstar Lambda : R) :
  0 < s ->
  is_orthogonal_map (P k) (P n) (hom_as_linear j) ->
  is_orthogonal_map (P l) (P n) (hom_as_linear i) ->
  (forall x y, P n (j x) (i y) = 0) ->
  (forall z, z = j (p z)+i (q z)) ->
  cancel j p -> cancel i q -> (forall y, p (i y) = 0) ->
  (set_val T : Hom (E n) (E n)) = hom_comp j p ->
  norm_class_all_orders (hN k) (hN l) A u ->
  norm_class_all_orders (hN k) (hN l) setT v ->
  (forall x, N k x <= 3*s/2 -> v x = u x) ->
  (forall x, has_norm_differential (N k) (N l) setT v x (D x)) ->
  (forall x, has_norm_differential (N k) (@euclidean_operator_norm R k l) setT D x (D2 x)) ->
  cstar*Lambda <= 1/16 ->
  (forall x, N l (v x) <= s/16) ->
  (forall x y, N l (D x y) <= cstar*Lambda*N k y) ->
  (forall x y z, N l (D2 x y z) <= (cstar*Lambda/s)*(N k y*N k z)) ->
  (forall H, has_norm_differential NH abs setT Phi H (Dphi H)) ->
  (forall theta, is_elliptic_system_test B theta ->
    is_measure_integral (@euclidean_lebesgue_measure R k)
      (real_total_integrand (fun x => Dphi (diff A u x) (diff setT theta x))) 0%E) ->
  (forall x, N l (v x) <= s/16) /\
    (forall x y, N l (D x y) <= cstar*Lambda*N k y) /\
    (forall x y z, N l (D2 x y z) <= (cstar*Lambda/s)*(N k y*N k z)) /\
    ((16*s)%:E <= federer1959_reach M)%E /\
    (@mk2_height_curvature_bound R n k M <= ((16*s)^-1)%:E)%E /\
    (forall z, M z -> N k (p z) < 3*s/2 -> @allard_is_finite_mean_curvature R n k M z 0) /\
    forall z, cyl z ->
      [ /\ federer1959_unp M z,
        (federer1959_distance M z <= (17*s/16)%:E)%E &
        N k (p (federer1959_nearest_point M z)) < 3*s/2 ].
Proof.
move=> s0 is_j is_i orth split_coord pp qq pq plane smooth_u smooth_v agrees diff_v diff_D
  small height first_bound second_bound diff_Dphi equation.
have first_small x y : N l (D x y) <= (1/16)*N k y.
  exact: le_trans (first_bound x y) (ler_wpM2r (inner_norm_nonnegative (IP k) y) small).
have second_small x y z : N l (D2 x y z) <= (16*s)^-1*(N k y*N k z).
  apply: le_trans (second_bound x y z) _.
  have inverse0 : 0 <= s^-1 by rewrite invr_ge0 (ltW s0).
  have compare : cstar*Lambda/s <= (16*s)^-1.
    have scaled := @ler_wpM2r R s^-1 inverse0 _ _ small.
    rewrite div1r in scaled.
    by rewrite invfM.
  exact (@ler_wpM2r R (N k y*N k z)
    (mulr_ge0 (inner_norm_nonnegative (IP k) y) (inner_norm_nonnegative (IP k) z)) _ _ compare).
have [reach curvature] := @mk2_9_13_comparison_reach_curvature R k l p q j i v D D2 s
  is_j is_i orth split_coord s0 (smooth_v 2%N) diff_v diff_D first_small second_small.
have [manifold_Sigma minimal_Sigma] := @mk2_9_13_comparison_solution_minimal R k l p q s u Dphi
  s0 is_j is_i orth split_coord pp qq pq smooth_u diff_Dphi equation.
pose C := hom_comp j (@euclidean_first_block_map R k l)+hom_comp i (@euclidean_last_block_map R k l).
have pair_C := @mk2_9_13_comparison_coordinate_isometry R k l j i is_j is_i orth.
have norm_C : forall z, N n (C z) = N n z := orthogonal_map_norm (IP n) (IP n) pair_C.
have onto_C := @mk2_9_13_comparison_coordinate_onto R k l p q j i split_coord.
have [Cinv [IC [CI _]]] := @norm_linear_isometry_inverse_exists R (E n) (E n)
  (N n) (N n) (hN n) (hN n) C norm_C onto_C.
have manifold_M : @is_euclidean_submanifold R n k 2 M.
  rewrite -(@mk2_9_13_comparison_coordinate_image R k l j i v).
  exact: (@mk2_9_13_comparison_isometric_submanifold R n k C Cinv IC CI norm_C _ 2%N
    (@mk2_graph_submanifold R k l setT v 2%N (smooth_v 2%N))).
have cancel_chart f : cancel (w f) p.
  by move=> x; rewrite (linD (hom_linear p)) pp pq addr0.
have locally_equal x : N k x < 3*s/2 -> w v x = w u x.
  by move=> near; rewrite agrees //; exact: ltW.
have minimal z : M z -> N k (p z) < 3*s/2 -> @allard_is_finite_mean_curvature R n k M z 0.
  move=> Mz near.
  apply: (@mk2_9_13_comparison_graph_curvature_local R n k p (w u) (w v) s z 0
    s0 (cancel_chart u) (cancel_chart v) locally_equal (manifold_Sigma 2%N) manifold_M Mz near).
  apply: minimal_Sigma.
  have [_ local] := @mk2_9_13_comparison_graph_agreement R n k p (w u) (w v) s
    s0 (cancel_chart u) (cancel_chart v) locally_equal.
  exact: (local z near).2 Mz.
have norm_i y : N n (i y) = N l y := orthogonal_map_norm (IP l) (IP n) is_i y.
have residual x : w v x-j x = i (v x) by rewrite addrC addKr.
have slope x y : N l (v x-v y) <= (1/16)*N k (x-y).
  apply: (@norm_differential_convex_bound R (E k) (E l) (N k) (N l) (hN k) (hN l)
    setT setT v (1/16) _ _ _ x y I I).
  - exact: (fun _ _ _ _ _ _ _ => Logic.I).
  - by rewrite divr_ge0 ?ler0n.
  - by move=> z _; exists (D z); split; [exact: diff_v | exact: first_small].
have nearby x : N n (w v x-j x) <= s/16.
  by rewrite residual norm_i; exact: height.
have residual_slope x y : N n ((w v x-j x)-(w v y-j y)) <= (1/16)*N k (x-y).
  by rewrite !residual -!hom_as_linearE -linearB hom_as_linearE norm_i; exact: slope.
have differentiable x : exists L, has_norm_differential (N k) (N n) setT (w v) x L.
  have smooth t : norm_class (hN k) (hN n) setT (w v) t.
    apply: (@norm_class_add R (E k) (E n) (N k) (N n) (hN k) (hN n) setT j (fun y => i (v y)) t).
    - have norm_j y : N n (j y) = N k y := orthogonal_map_norm (IP k) (IP n) is_j y.
      exact: (@norm_class_linear R (E k) (E n) (N k) (N n) (hN k) (hN n) setT j t
        (fun y _ => norm_full_domain_interior (N k) y)
        (@norm_linear_isometry_bounded R (E k) (E n) (N k) (N n) j norm_j)).
    - exact: (@norm_class_postcompose_linear R (E k) (E l) (E n) (N k) (N l) (N n)
        (hN k) (hN l) (hN n) setT v i t
        (@norm_linear_isometry_bounded R (E l) (E n) (N l) (N n) i norm_i) (smooth_v t)).
  have [L actual] := (norm_class_firstP (hN k) (hN n) setT (w v)).1 (smooth 1%N).
  exists (L x).
  exact: (@norm_class_one_differential R (E k) (E n) (N k) (N n) setT (w v) L actual x Logic.I).
have adjoint_j : is_adjoint (P k) (P n) (hom_as_linear j) (hom_as_linear p).
  move=> x z; rewrite !hom_as_linearE (inner_symmetric (IP n) (j x)) euclidean_rectangular_adjoint_pairing.
  exact (inner_symmetric (IP k) x (p z)).
split; first exact: height.
split; first exact: first_bound.
split; first exact: second_bound.
split; first exact: reach.
split; first exact: curvature.
split; first exact: minimal.
exact: (@mk2_9_13_comparison_nearest R n k (w v) p j T s is_j adjoint_j
  (cancel_chart v) plane s0 nearby residual_slope differentiable reach).
Qed.

End DecayComparisonGraphs.
