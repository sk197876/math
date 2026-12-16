(** Kolasiński, Lemma 9.14. Apply all three inequalities to the
    graph of the cutoff of the given common comparison solution. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates OrthogonalMaps AdjointUP InnerProductUP EuclideanRectangularAdjoint EuclideanHomOperator HomInner
  HilbertFormCompactness RealNormUP NormRegularity NormDifferentialUP CurrentMapDifferential MetricSubsetBackground MetricClosedBalls
  CoveringFamilyUP EuclideanBallVolume FiniteInnerSmoothSubmanifoldUP ExtendedRealBounds.
From Federer1959 Require Import ReachDefinition NearestPointContinuity NearestPointDisplacements.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement AllardFiniteTangentProjector AllardFiniteMeanCurvature.
From MK2 Require Import Section8LemmaSetting Section8TiltMeasures HeightCylinderGeometry HeightCurvatureBound
  DecayComparisonFrame DecaySetupScalars DecayCutoffGraphDifferential DecayCutoffGraphTangent ComparisonSmoothGraph
  DecayExcess DecayComparisonExcessFamily DecayLocalHeightTilt DecayComparisonTiltLocalSlope
  DecayComparisonPlaneGap DecayComparisonHeightExcess DecayLocalComparisonHeightBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonExcessAtScale.
Variables (R : realType) (m l Q : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H d := (Hom (E m) (E d)).
Local Notation op d := (@euclidean_operator_norm R m d).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variables (W : set (X n)) (V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (s epsilon Delta Lambda : R).
Variables (u v : X m -> X l) (D : X m -> H l) (D2 : X m -> Hom (E m) (H l)) (P : X m -> GA).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation w := (fun x : X m => (j x+i (v x) : X n)).
Local Notation M := (w @` setT).
Local Notation tangent := (@allard_finite_tangent_projector R n m M).
Local Notation U := [set x : X m | N m (x-0) < 32*s].
Local Notation Du := (@current_map_differential R m l U u).
Local Notation A := (@metric_open_ball R (X m) (0:X m) (4*s)).
Local Notation Dbase := (@metric_closed_ball R (X m) (0:X m) (s/2)).
Local Notation C t := (@mk2_closed_cylinder R n m T (0:X n) t t).
Local Notation B t := (@metric_closed_ball R (X n) (0:X n) t).
Local Notation beta := (@mk2_9_8_beta R m l W T (0:X n) s V M).
Local Notation phi := (@mk2_9_8_phi R m l W T (0:X n) s V p q A u).
Local Notation psi := (fine (@mk2_9_8_psi R m l W T (0:X n) (s/2) V p A P)).
Local Notation proj F := (set_val (F : GA) : Hom (E n) (E n)).

Theorem mk2_9_14_excesses_of_cutoff_comparison :
  (0 < m < n)%N -> 0 < s -> 0 < epsilon -> 0 <= Delta -> 0 <= Lambda <= 1/16 ->
  mk2_8_2_projections T p q -> allard_local_varifold V ->
  @allard_local_total_first_variation R n m W V W = 0%E -> C (2*s) `<=` W ->
  norm_class_all_orders (GN m) (GN l) U u -> norm_class_all_orders (GN m) (GN l) setT v ->
  (forall x, N m x <= 3*s/2 -> v x = u x) ->
  (forall x, has_norm_differential (N m) (N l) setT v x (D x)) ->
  (forall x, has_norm_differential (N m) (op l) setT D x (D2 x)) ->
  (forall x a, N l (D x a) <= Lambda*N m a) ->
  (forall x a b, N l (D2 x a b) <= (Lambda/s)*(N m a*N m b)) ->
  (forall x, Dbase x -> op l (Du x) <= Delta*epsilon) ->
  (forall x y, Dbase x -> proj (P x) y = y <-> range (j+hom_comp i (Du x)) y) ->
  ((16*s)%:E <= @federer1959_reach R n M)%E ->
  (@mk2_height_curvature_bound R n m M <= ((16*s)^-1)%:E)%E ->
  (forall z, M z -> N m (p z) < 3*s/2 -> @allard_is_finite_mean_curvature R n m M z 0) ->
  (forall z, C s z -> [ /\ federer1959_unp M z,
    (federer1959_distance M z <= (17*s/16)%:E)%E &
    N m (p (federer1959_nearest_point M z)) < 3*s/2 ]) ->
  (forall t, t = s \/ t = s/2 -> (local_varifold_weight V (C t) <= (2*Q%:R*omega*(4*t)^+m)%:E)%E) ->
  (mk2_squared_tilt T (allard_local_to_ambient V) (B s) <=
    ((((2:R)^+m*2)^-1*epsilon^+2)*s^+m)%:E)%E ->
  [ /\ psi <= (@mk2_9_2_height_constant R m Q Delta)*epsilon,
    psi <= (@mk2_9_2_height_tilt_constant R n m)*fine beta,
    (beta <= phi)%E, beta \is a fin_num &
    fine beta <= (17/16)*Num.sqrt (2*Q%:R*omega*4^+m) ].
Proof.
move=> dim s0 epsilon0 Delta0 Lambda_range frame is_V stationary big_W smooth_u smooth_v agrees diff_v diff_D
  slope curvature small_raw fixed_raw reach curvature_M minimal nearest mass tilt.
have [is_j [is_i [_ [split_z [pj [_ [_ [_ plane]]]]]]]] := mk2_9_2_comparison_frame frame.
have adjoint : is_adjoint (@euclidean_inner_product R m) (@euclidean_inner_product R n) (hom_as_linear j) (hom_as_linear p).
  move=> x z; rewrite !hom_as_linearE (inner_symmetric (IP n) (j x)) euclidean_rectangular_adjoint_pairing.
  exact (inner_symmetric (IP m) x (p z)).
have [section_w smooth_w actual_w slope_w curvature_w] := @mk2_9_14_cutoff_graph_differential_bounds R m l T p q v D D2 Lambda s
  s0 Lambda_range frame smooth_v diff_v diff_D slope curvature.
have smooth_M := @mk2_10_13_smooth_graph_is_submanifold R m l T p q v frame smooth_v.
have manifold := @euclidean_smooth_submanifold_class R n m M smooth_M 2%N.
have derivative : forall x, Dbase x -> D x = Du x := @mk2_9_14_cutoff_derivative_on_comparison_base R m l s u v D
  s0 smooth_u agrees diff_v.
have expect x : Dbase x -> exists Dw : H n,
    has_norm_differential (N m) (N n) setT w x Dw /\ forall y, proj (P x) y = y <-> range Dw y.
  move=> Hx; exists (j+hom_comp i (D x)); split; first exact: actual_w.
  rewrite (derivative x Hx); move=> y; exact: (fixed_raw x y Hx).
have [cont_T chart] := @mk2_9_14_tangent_of_cutoff_comparison R m l T p q w P s s0 frame section_w smooth_w expect.
have psi_beta := @mk2_9_14_local_height_controls_comparison_tilt R m l W V T p j A P s w (fun x => j+hom_comp i (D x))
  dim s0 big_W is_V stationary manifold is_j adjoint section_w slope_w actual_w curvature_w cont_T chart
  curvature_M reach minimal nearest.
have beta_phi := @mk2_9_14_comparison_height_excess R m l W V T p q j i s u v s0 is_V frame is_i split_z agrees.
have two_half : 2*(s/2) = s by rewrite mulrC divfK ?pnatr_eq0.
have half0 : 0 < s/2 by rewrite divr_gt0 ?ltr0n.
have nested (t : R) (t0 : 0 < t) : C t `<=` C (2*t).
  exact: subset_trans (@mk2_cylinder_inner_to_outer R n m T (0:X n) t t0) (@interior_subset (X n) _).
have half_full : C (s/2) `<=` C s by have h := nested (s/2) half0; rewrite two_half in h.
have inside_s : C s `<=` W := subset_trans (nested s s0) big_W.
have j_cyl x : N m x <= s/2 -> C (s/2) (j x).
  move=> near.
  have pj_fix : proj T (j x) = j x by rewrite plane hom_compE pj.
  split.
  - by rewrite subr0 pj_fix (orthogonal_map_norm (IP m) (IP n) is_j).
  change (is_true (N n ((hom_of_linear (linear_id (E n))-proj T) (j x-0)) <= s/2)).
  by rewrite (linB (hom_eval_linear _)) subr0 hom_of_linearE pj_fix subrr inner_norm0 ltW.
have field_base x : N m x <= s/2 -> tangent (w (p (j x))) = proj (P x).
  move=> near; have eq := (chart _ (j_cyl x near)).2.
  rewrite pj; by rewrite pj in eq.
have plane_bound x : N m x <= s/2 -> @euclidean_operator_norm R n n (proj (P x)-proj T) <= Delta*epsilon.
  move=> near.
  have near_x : Dbase x by rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
  apply: le_trans _ (small_raw x near_x).
  exact: (@mk2_9_14_tangent_gap_le_slope R m l T (P x) p q (Du x) frame (fun z => fixed_raw x z near_x)).
have psi_small := @mk2_9_14_comparison_tilt_from_cylinder_base_slope R m l Q W V T p q A P
  (fun z => tangent (w (p z))) (s/2) epsilon Delta (Delta*epsilon)
  half0 epsilon0 (mulr_ge0 Delta0 (ltW epsilon0)) (lexx _) frame is_V (subset_trans half_full inside_s)
  (fun z Cz => (chart z Cz).1) cont_T field_base plane_bound (mass _ (or_intror erefl)) (ltac:(by rewrite two_half)).
have finite_distance z : C s z -> federer1959_unp M z /\ (0 <= federer1959_distance M z <= (17*s/16)%:E)%E.
  move=> Cz; have [unique bounded _] := nearest z Cz.
  split; first exact unique.
  apply/andP; split; last exact bounded.
  apply: le_ereal_inf_tmp=> _ [a _ <-].
  by rewrite lee_fin inner_norm_nonnegative.
have [beta_finite beta_cap] := @mk2_9_25_uniform_height_of_local_comparison R m l Q W V T M s
  s0 is_V inside_s finite_distance (mass _ (or_introl erefl)).
by split.
Qed.

End DecayComparisonExcessAtScale.
