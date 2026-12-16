(** MK2, proof of Lemma 9.13. Apply the minimal-graph
    argument to the solution of the original area equation
    supplied by Lemma 7.6. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal ereal topology lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerMetric InnerNorm InnerNormTopologyAdapters InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps
  NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional NormClassOneUP
  NormFiniteLinearBound NormBoundedLinearTopology NormLinearIsometryInverse NormOpenDomainLaws
  EuclideanSubmanifoldUP SubmanifoldOpenRestriction OrthogonalMaps
  EuclideanRectangularAdjoint EuclideanHomInnerCharts EuclideanBlockLinearMaps
  EuclideanJacobianMeasurable EuclideanLebesgueDimensions EuclideanLebesgueCompactInner
  MetricClosedBalls CoveringFamilyUP CoveringFamilyLaws MetricBoundedClosureLaws LipschitzUP
  MeasureUP MeasureSubsetIntegral MeasureIntegralUP BorelRegularMeasureUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP PartialFunctionUP PartialZeroExtension SmoothCompactSet
  CurrentMapDifferential EllipticSystemForms.
From Allard Require Import AllardHomInnerProduct AllardFiniteMeanCurvature AllardZeroSetTangencyOpen.
From Menne2012 Require Import GraphVariationEnergy.
From MK2 Require Import AreaIntegrand AreaIntegrandGraph ReachGraphCharts
  DecayComparisonSolutionExtension DecayComparisonGraphCalculus DecayComparisonCoordinates
  DecayComparisonCurvatureIsometry DecayComparisonJacobian DecaySolutionAreaTests
  DecayComparisonMinimalGraph DecayComparisonLocalGraph.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonSolutionMinimal.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation XN d := (real_norm_metric_space (hN d)).
Local Notation adj := euclidean_rectangular_adjoint.
Local Notation Phi := (@mk2_7_2_area_integrand R k l).
Local Notation HH := (Hom (E k) (E l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation hH := (inner_norm_real_norm (@euclidean_hom_inner_productP R k l)).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation diff := (@current_map_differential R k l).
Local Notation first := (@euclidean_first_block_map R k l).
Local Notation last := (@euclidean_last_block_map R k l).
Local Notation inj1 := (@euclidean_first_injection_map R k l).
Local Notation inj2 := (@euclidean_last_injection_map R k l).
Variables (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (adj p).
Local Notation i := (adj q).
Local Notation C := (hom_comp j first + hom_comp i last).
Variables (s : R) (u : E k -> E l).
Local Notation U := [set x : X k | N k x < 32*s].
Local Notation B := [set x : X k | N k x < 8*s].
Local Notation A := [set x : X k | N k x < 4*s].
Local Notation w f := (fun x : X k => j x+i (f x)).
Local Notation Sigma := ((w u) @` A).

Theorem mk2_9_13_comparison_solution_minimal (Dphi : HH -> Hom HH R^o) :
  0 < s ->
  is_orthogonal_map (P k) (P n) (hom_as_linear j) ->
  is_orthogonal_map (P l) (P n) (hom_as_linear i) ->
  (forall x y, P n (j x) (i y) = 0) ->
  (forall z, z = j (p z)+i (q z)) ->
  cancel j p -> cancel i q -> (forall y, p (i y) = 0) ->
  norm_class_all_orders (hN k) (hN l) U u ->
  (forall T, has_norm_differential NH abs setT Phi T (Dphi T)) ->
  (forall theta, is_elliptic_system_test B theta ->
    is_measure_integral L (real_total_integrand (fun x => Dphi (diff U u x) (diff setT theta x))) 0%E) ->
  (forall t, @is_euclidean_submanifold R n k t Sigma) /\
  forall z, Sigma z -> @allard_is_finite_mean_curvature R n k Sigma z 0.
Proof.
move=> s0 is_j is_i orth split_coord pp qq pq smooth_u diff_Dphi equation.
have [v [c [smooth_v c0 bounded_v value_v derivative_v]]] :=
  @mk2_9_13_comparison_solution_extension R k l s u s0 smooth_u.
pose f : X k -> X n := w v.
have pair_C := @mk2_9_13_comparison_coordinate_isometry R k l j i is_j is_i orth.
have norm_C : forall z, N n (C z) = N n z := orthogonal_map_norm (IP n) (IP n) pair_C.
have onto_C := @mk2_9_13_comparison_coordinate_onto R k l p q j i split_coord.
have [Cinv [IC [CI _]]] := @norm_linear_isometry_inverse_exists R (E n) (E n)
  (N n) (N n) (hN n) (hN n) C norm_C onto_C.
have global_manifold t : @is_euclidean_submanifold R n k t (f @` setT).
  rewrite -(@mk2_9_13_comparison_coordinate_image R k l j i v).
  exact: (@mk2_9_13_comparison_isometric_submanifold R n k C Cinv IC CI norm_C _ t
    (@mk2_graph_submanifold R k l setT v t (smooth_v t))).
have section x : p (f x) = x.
  by rewrite /f (linD (hom_linear p)) pp pq addr0.
have at_base x : A x -> f x = w u x.
  by move=> Ax; rewrite /f (value_v x (ltW Ax)).
have graph_A : f @` A = Sigma.
  apply/seteqP; split=> _ [x Ax <-]; exists x=> //.
  - exact: esym (at_base x Ax).
  - exact: at_base.
have ball_A : A = @metric_open_ball R (X k) 0 (4*s).
  apply/seteqP; split=> x.
  - change (N k x < 4*s -> mdist (0 : X k) x < 4*s).
    by rewrite inner_metric_distanceE sub0r inner_normN.
  - change (mdist (0 : X k) x < 4*s -> N k x < 4*s).
    by rewrite inner_metric_distanceE sub0r inner_normN.
have open_A : open A by rewrite ball_A; exact: metric_open_ball_open.
have hA x : A x -> norm_domain_interior (N k) A x := open_norm_domain_interior open_A.
have hB x : B x -> norm_domain_interior (N k) B x.
  move=> Bx.
  exists (8*s-N k x); split; first by rewrite subr_gt0.
  move=> h small; change (is_true (N k (x+h) < 8*s)).
  apply: le_lt_trans (inner_norm_triangle (IP k) x h) _.
  by move: small; lra.
have A_B : A `<=` B by move=> x Ax; apply: lt_trans Ax _; rewrite (ltr_pM2r s0) ltr_nat.
have bounded_A : metric_set_bounded A.
  rewrite ball_A.
  apply: (@metric_bounded_subset R (X k) _ (metric_closed_ball (0:X k) (4*s))).
  - move=> x; exact: ltW.
  - by apply: covering_closed_ball_bounded; rewrite mulr_ge0 ?ler0n ?ltW.
have measurable : measure_measurable L A.
  exact: (borel_regular_open_measurable (euclidean_lebesgue_borel_regular R k) open_A).
have U_A_open : @open (XN n) (p @^-1` A).
  have bounded := @norm_finite_linear_bounded R (E n) (E k) (N n) (N k) (hN n) (hN k)
    n _ (@coordinate_basisP R n) p.
  have continuous := @norm_bounded_linear_continuous R (E n) (E k) (N n) (N k)
    (hN n) (hN k) p bounded.
  exact: ((continuousP (p : XN n -> XN k)).1 continuous A ((inner_norm_openP (IP k) A).1 open_A)).
have local_manifold t : @is_euclidean_submanifold R n k t (f @` A).
  have cut : f @` A = (f @` setT) `&` (p @^-1` A).
    apply/seteqP; split.
    - move=> _ [x Ax <-]; split; first by exists x.
      by change (A (p (f x))); rewrite section.
    - move=> _ [[x _ <-] inside].
      exists x; last by [].
      by change (A (p (f x))) in inside; rewrite section in inside.
  rewrite cut; exact: euclidean_submanifold_open_restriction (global_manifold t) U_A_open.
have norm_j x : N n (j x) = N k x := orthogonal_map_norm (IP k) (IP n) is_j x.
have norm_i y : N n (i y) = N l y := orthogonal_map_norm (IP l) (IP n) is_i y.
have lipschitz : is_metric_lipschitz setT f.
  exists (1+c); split; first by rewrite addr_gt0 ?ltr01.
  split; first by rewrite addr_ge0 ?ler01 ?ltW.
  move=> x y _ _; rewrite !inner_metric_distanceE /f opprD addrACA
    -!(linB (hom_linear j)) -!(linB (hom_linear i)).
  apply: le_trans (inner_norm_triangle (IP n) _ _) _.
  rewrite norm_j norm_i mulrDl mul1r.
  by rewrite lerD2l; exact: bounded_v x y.
have smooth_local t : norm_class (hN k) (hN l) A v t.
  exact: (@norm_class_open_restriction R (E k) (E l) (N k) (N l) (hN k) (hN l)
    setT A v t (fun _ _ => I) hA (smooth_v t)).
have smooth_graph t : norm_class (hN k) (hN n) setT f t.
  apply: (@norm_class_add R (E k) (E n) (N k) (N n) (hN k) (hN n) setT j (fun x => i (v x)) t).
  - exact: (@norm_class_linear R (E k) (E n) (N k) (N n) (hN k) (hN n) setT j t
      (fun x _ => norm_full_domain_interior (N k) x)
      (@norm_linear_isometry_bounded R (E k) (E n) (N k) (N n) j norm_j)).
  - exact: (@norm_class_postcompose_linear R (E k) (E l) (E n) (N k) (N l) (N n)
      (hN k) (hN l) (hN n) setT v i t
      (@norm_linear_isometry_bounded R (E l) (E n) (N l) (N n) i norm_i) (smooth_v t)).
have local_smooth_graph t : norm_class (hN k) (hN n) A f t.
  exact: (@norm_class_open_restriction R (E k) (E n) (N k) (N n) (hN k) (hN n)
    setT A f t (fun _ _ => I) hA (smooth_graph t)).
have [D [B2 [D2 [F [Da [diff_v [diff_f [diff_J [second [symmetric [diff_Phi [smooth_area [diff_area chain_area]]]]]]]]]]]]] :=
  @mk2_9_13_comparison_graph_calculus R k l n A v j i smooth_local.
pose J x := j+hom_comp i (D x).
have chart_matrix x : hom_comp C (inj1+hom_comp inj2 (D x)) = J x.
  apply: hom_ext=> y; rewrite /C /J !hom_compE !hom_addE !hom_compE.
  rewrite (linD (hom_linear first)) (linD (hom_linear last)) ?hom_compE.
  change (j (@euclidean_first_block R k l (@euclidean_first_injection R k l y) +
      @euclidean_first_block R k l (@euclidean_last_injection R k l (D x y))) +
    i (@euclidean_last_block R k l (@euclidean_first_injection R k l y) +
      @euclidean_last_block R k l (@euclidean_last_injection R k l (D x y))) = j y+i (D x y)).
  by rewrite euclidean_first_block_injectionK euclidean_last_block_injectionK
    euclidean_first_block_last_injection euclidean_last_block_first_injection addr0 add0r.
have jacobian x : A x -> partial_function_graph (extended_euclidean_jacobian f) x (Phi (D x))%:E.
  move=> Ax.
  have [Df df] := (norm_class_firstP (hN k) (hN n) setT f).1 (smooth_graph 1%N).
  have total := @norm_class_one_differential R (E k) (E n) (N k) (N n) setT f Df df x Logic.I.
  have local := @norm_differential_restrict R (E k) (E n) (N k) (N n) setT A f x (Df x)
    (fun _ _ => I) (hA x Ax) total.
  have same := @norm_differential_unique R (E k) (E n) (N k) (N n) (hN k) (hN n) A f x
    (Df x) (J x) local (diff_f x Ax).
  rewrite same -chart_matrix in total.
  exact: (@mk2_9_13_comparison_graph_jacobian R k l n C f x (D x) pair_C total).
have positive x : A x -> 0 < Phi (D x).
  by move=> _; rewrite -(mk2_7_3_area_nonparametric (0:E n)); exact: menne2012_2_6_graph_linear_area_positive.
have applied_area x : A x -> F (D x) = Dphi (diff U u x).
  move=> Ax.
  have raw := @current_map_differential_actual R k l setT v smooth_v x Logic.I.
  have restricted := @norm_differential_restrict R (E k) (E l) (N k) (N l) setT A v x (diff setT v x)
    (fun _ _ => I) (hA x Ax) raw.
  have same := @norm_differential_unique R (E k) (E l) (N k) (N l) (hN k) (hN l) A v x
    (D x) (diff setT v x) (diff_v x Ax) restricted.
  have eq_D : D x = diff U u x := etrans same (derivative_v x (ltW Ax)).
  rewrite -eq_D.
  exact: (@norm_differential_unique R HH R^o NH abs hH (@scalar_absolute_value_norm R) setT Phi
    (D x) (F (D x)) (Dphi (D x)) (diff_Phi _) (diff_Dphi _)).
have base_test (K : smooth_compact_set (hN k) setT) (psi : E k -> R^o)
    (Dpsi : E k -> Hom (E k) R^o) v0 :
    smooth_compact_carrier K `<=` A ->
    (forall x, ~ smooth_compact_carrier K x -> psi x = 0) ->
    norm_class_all_orders (hN k) (@scalar_absolute_value_norm R) setT psi ->
    (forall x, has_norm_differential (N k) abs setT psi x (Dpsi x)) ->
    is_measure_subset_integral L A
      (real_total_integrand (fun x => F (D x) (rank_one_map (Dpsi x) v0))) 0%E.
  move=> K_A off_K smooth_psi diff_psi.
  have original := @mk2_9_13_comparison_scalar_area_test R k l A B (fun x => Dphi (diff U u x))
    K psi Dpsi v0 hB K_A A_B smooth_psi diff_psi off_K equation.
  apply: (@measure_integral_graph_equivalent R (X k) L _ _ 0%E _ original)=> x y.
  case: (pselect (A x))=> Ax.
  - by rewrite !(partial_function_zero_extension_on _ _ _ Ax) !real_total_integrand_graph applied_area.
  - by rewrite !partial_function_zero_extension_off.
have A0 : A (0:E k) by change (is_true (N k (0:E k) < 4*s)); rewrite inner_norm0 mulr_gt0 ?ltr0n.
have graph0 : (f @` A) (f 0) by exists (0:E k).
have dim : (k <= n)%N by rewrite leq_addr.
have minimal := @mk2_9_13_comparison_graph_minimal R k l n A f p q D D2 B2
  (fun x => F (D x)) Da hA (f 0) dim graph0 (local_manifold 1%N) (local_manifold 2%N)
  open_A bounded_A lipschitz measurable (fun x _ => section x) pp qq pq split_coord
  local_smooth_graph diff_f jacobian positive smooth_area diff_J (fun x r t _ => second x r t)
  symmetric (fun x _ => diff_Phi (D x)) diff_area (fun x v0 _ => chain_area x v0) base_test.
split.
- by move=> t; rewrite -graph_A; exact: local_manifold.
- by rewrite graph_A in minimal.
Qed.

End DecayComparisonSolutionMinimal.
