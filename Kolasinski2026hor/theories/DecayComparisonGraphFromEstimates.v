(** MK2, 9.13. Apply the cutoff graph conclusions to the joint
    first and second derivative estimate of 9.12. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerMetric InnerNormInequalities RealNormUP
  HilbertFormCompactness MetricClosedBalls CoveringFamilyUP CurrentMapDifferential
  NormRegularity NormDifferentialUP NormHigherDifferentialUP ContinuousMultilinearUP ContinuousMultilinearSealed
  ContinuousMultilinearNorm RegularityStatement EuclideanHomOperator EuclideanRectangularAdjoint OrthogonalMaps
  EuclideanLebesgueDimensions MeasureIntegralUP SummableRealFunctionUP EllipticSystemForms MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardFiniteMeanCurvature.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From MK2 Require Import AreaIntegrand HeightCurvatureBound HeightCylinderGeometry DecayComparisonCutoff
  DecayComparisonDerivativeFields.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonGraphFromEstimates.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X := (inner_metric_space (IP k)).
Local Notation Xn := (inner_metric_space (IP n)).
Local Notation H := (Hom (E k) (E l)).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation Z j := (@ContinuousMultilinear.space R j (E k) R^o (N k) abs (hN k) hAbs).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j (E k) R^o (N k) abs (hN k) hAbs).
Local Notation ZN j := (@ContinuousMultilinear.norm R j (E k) R^o (N k) abs (hN k) hAbs).
Local Notation UZN j := (@ContinuousMultilinear.norm R j (E k) (E l) (N k) (N l) (hN k) (hN l)).
Local Notation U r := (@metric_open_ball R X (0:X) r).
Local Notation B r := (@metric_closed_ball R X (0:X) r).
Variables (p : Hom (E n) (E k)) (q : Hom (E n) (E l)) (T : projection_grassmann R n k).
Variables (s c1 c2 cp Lambda : R) (u : E k -> E l) (chi : E k -> R^o).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation cstar := ((1+c1+c2)*(3+cp)).
Local Notation v := (@mk2_9_11_comparison_cutoff R k l s chi u).
Local Notation M := ((fun x : X => j x+i (v x)) @` setT).
Local Notation cyl := (@mk2_closed_cylinder R n k T (0:Xn) s s).
Local Notation D := (@current_map_differential R k l (U (32*s)) u).
Local Notation D2 := (@regularity_jet R k (E l) _ (IP l) (U (32*s)) u 2%N).
Local Notation onorm := (@euclidean_operator_norm R k l).
Local Notation Phi := (@mk2_7_2_area_integrand R k l).

Theorem mk2_9_13_comparison_graph_from_decay_estimates
    (F : E k -> Z 1%N) (G : E k -> Z 2%N) (Dphi : H -> Hom H R^o) :
  0 < s -> 0 <= cp -> 0 <= c1 -> 0 <= c2 -> 0 <= Lambda -> cstar*Lambda <= 1/16 ->
  is_orthogonal_map (P k) (P n) (hom_as_linear j) ->
  is_orthogonal_map (P l) (P n) (hom_as_linear i) ->
  (forall x y, P n (j x) (i y) = 0) ->
  (forall z, z = j (p z)+i (q z)) ->
  cancel j p -> cancel i q -> (forall y, p (i y) = 0) ->
  (set_val T : Hom (E n) (E n)) = hom_comp j p ->
  norm_class_all_orders (hN k) hAbs setT chi ->
  norm_class_all_orders (hN k) (hN l) (U (32*s)) u ->
  (forall x, N k x <= 3/2 -> chi x = 1) ->
  (forall x, 7/4 < N k x -> chi x = 0) ->
  (forall x, 0 <= chi x <= 1) ->
  (forall x, has_norm_higher_differential (N k) (fun d => ev d) (fun d => ZN d) setT chi 1%N x (F x)) ->
  (forall x, has_norm_higher_differential (N k) (fun d => ev d) (fun d => ZN d) setT chi 2%N x (G x)) ->
  (forall x, ZN 1%N (F x) <= c1) -> (forall x, ZN 2%N (G x) <= c2) ->
  (forall x, B (4*s) x -> N l (u x) <= cp*Lambda*s) ->
  (forall x y, B (4*s) x -> B (2*s) y -> onorm (D x)+(32*s)*UZN 2%N (D2 y) <= Lambda) ->
  (forall H, has_norm_differential NH abs setT Phi H (Dphi H)) ->
  (forall theta, is_elliptic_system_test (U ((32*s)/4)) theta ->
    is_measure_integral (@euclidean_lebesgue_measure R k)
      (real_total_integrand (fun x => Dphi (D x) (@current_map_differential R k l setT theta x))) 0%E) ->
  exists (Dv : E k -> H) (D2v : E k -> Hom (E k) H),
    (forall x, has_norm_differential (N k) (N l) setT v x (Dv x)) /\
    (forall x, has_norm_differential (N k) onorm setT Dv x (D2v x)) /\
    (forall x, N l (v x) <= s/16) /\
    (forall x a, N l (Dv x a) <= (cstar*Lambda)*N k a) /\
    (forall x a b, N l (D2v x a b) <= (cstar*Lambda/s)*(N k a*N k b)) /\
    ((16*s)%:E <= federer1959_reach M)%E /\
    (@mk2_height_curvature_bound R n k M <= ((16*s)^-1)%:E)%E /\
    (forall z, M z -> N k (p z) < 3*s/2 -> @allard_is_finite_mean_curvature R n k M z 0) /\
    forall z, cyl z ->
      [ /\ federer1959_unp M z,
        (federer1959_distance M z <= (17*s/16)%:E)%E &
        N k (p (federer1959_nearest_point M z)) < 3*s/2 ].
Proof.
move=> s0 cp0 c10 c20 Lambda0 small is_j is_i orth split_coord pp qq pq plane
  smooth_chi smooth_u plateau outside range chi_first chi_second first_chi second_chi
  height derivative diff_Phi equation.
have open_ball r : U r = [set x : E k | N k x < r].
  by apply/seteqP; split=> x; rewrite /metric_open_ball /= inner_metric_distanceE sub0r inner_normN.
have closed_ball r x : B r x <-> N k x <= r.
  by change (is_true (mdist (0:X) x <= r) <-> is_true (N k x <= r));
    rewrite inner_metric_distanceE sub0r inner_normN.
have zero_in t : 0 <= t -> B t (0:X) by move=> t0; apply: (closed_ball t 0).2; rewrite inner_norm0.
have s32 : 0 < 32*s by rewrite mulr_gt0 ?ltr0n.
have first x : N k x < 4*s -> onorm (D x) <= Lambda.
  move=> Hx.
  have main := derivative x 0 ((closed_ball _ _).2 (ltW Hx)) (zero_in _ (mulr_ge0 (ler0n R 2) (ltW s0))).
  have N0 : 0 <= UZN 2%N (D2 0).
    exact: (real_seminorm_nonnegative (continuous_multilinear_norm_is_norm (hN l)
      (@ContinuousMultilinear.laws R 2%N (E k) (E l) (N k) (N l) (hN k) (hN l))).1 _).
  have scaled0 := mulr_ge0 (ltW s32) N0.
  apply: le_trans _ main; by rewrite lerDl.
have second y : N k y <= 2*s -> UZN 2%N (D2 y) <= Lambda/(32*s).
  move=> Hy.
  have main := derivative 0 y (zero_in _ (mulr_ge0 (ler0n R 4) (ltW s0))) ((closed_ball _ _).2 Hy).
  have N0 := real_seminorm_nonnegative (@euclidean_operator_norm_is_norm R k l).1 (D 0).
  rewrite ler_pdivlMr // mulrC.
  apply: le_trans _ main; by rewrite lerDr.
have at_ball : (32*s)/4 = 8*s by lra.
rewrite (open_ball (32*s)) in smooth_u first second equation.
rewrite at_ball (open_ball (8*s)) in equation.
exact: (@mk2_9_13_comparison_graph_of_cutoff_solution R k l s c1 c2 Lambda u chi p q T cp F G Dphi
  s0 cp0 c10 c20 Lambda0 small is_j is_i orth split_coord pp qq pq plane
  smooth_chi smooth_u plateau outside range chi_first chi_second first_chi second_chi
  (fun x Hx => height x ((closed_ball _ _).2 (ltW Hx))) first second diff_Phi equation).
Qed.

End DecayComparisonGraphFromEstimates.
