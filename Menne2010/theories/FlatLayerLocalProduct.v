(** Menne (2010), proof of 3.1, p. 379.
    Stationarity gives a local product with a transverse Radon
    measure concentrated on atoms of positive integral mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric Hom FiniteCoordinates
  NormRegularity NormConvexConnected NormLinearDomainLaws EuclideanDistributionMeasureContext
  MetricClosedBalls EuclideanClosedBallCompact EuclideanClosedBallVolume EuclideanLebesgueDimensions
  EuclideanLebesgueCompactInner MetricDensities PartialFunctionUP MeasureUP MeasureBasic
  RadonMeasureUP MeasureAlmostUP SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardFirstVariationFunctional AllardRectifiableSeries AllardRectifiableStructure AllardIntegralDensity.
From Menne2010 Require Import FlatLayerProductTests FlatLayerRectangleMass
  FlatLayerRectangleDensity FlatLayerCompactConcentration LayerNaturalMultiplicities.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerLocalProduct.
Variables (R : realType) (k l : nat).
Local Notation E n := (R_n R n).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation N n := (inner_norm (P n)).
Local Notation hN n := (inner_norm_real_norm (P n)).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation F n := (real_norm_metric_space (hN n)).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation GB := (grassmann_bundle R (k+l) k).
Variables (V : set GB -> \bar R) (T : projection_grassmann R (k+l) k).
Variables (p : Hom (E (k+l)) (E k)) (q : Hom (E (k+l)) (E l)).
Variables (G K : set X) (x0 : X) (r : R).
Local Notation mu := (varifold_weight V).
Local Notation A := [set x : F k | mdist (p x0 : F k) x < r].
Local Notation B := [set y : F l | mdist (q x0 : F l) y < r].
Local Notation atoms nu := [set y : F l | exists i : nat, (0 < i)%N /\ nu [set y] = (i%:R)%:E].
Local Notation cb Y a s := (@metric_closed_ball R Y a s).

Theorem menne_flat_layer_local_product :
  is_integral_varifold V -> open G -> is_stationary_in V G ->
  measure_almost_everywhere_on V ((@grassmann_bundle_point R (k+l) k) @^-1` G)
    [set z | z.2 = T] ->
  0 < r -> compact K -> K `<=` G ->
  (p @^-1` A) `&` (q @^-1` B) `<=` K ->
  continuous (p : X -> F k) -> continuous (q : X -> F l) ->
  (forall x y : X, (mdist x y)^+2 =
    (mdist (p x : F k) (p y : F k))^+2 + (mdist (q x : F l) (q y : F l))^+2) ->
  (forall y : F k, exists v, p v = y /\ q v = 0 /\ (set_val T : Hom (E (k+l)) (E (k+l))) v = v) ->
  exists nu : set (F l) -> \bar R, [ /\ is_measure nu, is_radon_measure nu,
    (closed (atoms nu) /\ nu (B `\` atoms nu) = 0%E),
    (forall z, A (p z) -> B (q z) -> partial_function_graph (metric_density k mu) z (nu [set q z])) &
    forall C D, compact C -> compact D -> C `<=` A -> D `<=` B ->
      mu ((p @^-1` C) `&` (q @^-1` D)) = (L C*nu D)%E ].
Proof.
move=> integral_V open_G stationary fixed_T r0 compact_K K_G covers cp cq squares directions.
have is_V := (integral_varifold_rectifiable integral_V).1.
have [measure_mu radon_mu] := allard_3_1 is_V.
have normal_radon_L : @is_radon_measure R (F k) L.
  exact: (menne_flat_layer_radon_coordinates (@euclidean_lebesgue_is_measure R k)).1 (@euclidean_lebesgue_radon R k).
have open_A := @metric_open_ball_open R (F k) (p x0) r.
have open_B := @metric_open_ball_open R (F l) (q x0) r.
have coordinate_distance (x : F k) : mdist (p x0 : F k) x = N k (x-p x0).
  by rewrite real_norm_metric_distanceE -[x-p x0]opprB inner_normN.
have connected_A : connected A.
  apply: (@norm_inner_convex_connected R (E k) (N k) (hN k)).
  have same : A = [set x : F k | N k (x-p x0) < r].
    by apply/seteqP; split=> x /=; rewrite coordinate_distance.
  by rewrite same; exact: (@norm_open_ball_convex R (E k) (N k) (hN k) (p x0) r).
have x0_A : A (p x0).
  change (mdist (p x0 : F k) (p x0) < r).
  by rewrite mdistxx.
have r_half0 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have half_inside : r/2 < r.
  by rewrite ltr_pdivrMr ?ltr0n // -[X in X < _]mulr1 (ltr_pM2l r0) ltr1n.
have ball_A : [set x : F k | N k (x-p x0) <= r/2] `<=` A.
  move=> x hx; change (mdist (p x0 : F k) x < r).
  rewrite coordinate_distance.
  exact: le_lt_trans hx half_inside.
have [nu [measure_nu radon_nu tests]] :=
  @menne_stationary_flat_layer_product_tests R k l (k+l) V T p q G K A B is_V open_G stationary
    fixed_T compact_K K_G covers cp cq (fun i => directions (@coordinate_basis R k i))
    (p x0) (r/2) open_A connected_A x0_A r_half0 ball_A.
have closed_coordinate_ball j (z : F j) t : compact (cb (F j) z t).
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R j))
    (@euclidean_closed_metric_ball_compact R j z t).
  have same : (fun y : inner_metric_space (P j) => (y : F j)) @`
      (cb (inner_metric_space (P j)) z t) = cb (F j) z t.
    by apply/seteqP; split=> y; [move=> [z0 hz0 <-]; exact: hz0 | move=> hy; exists y].
  by rewrite same in h.
pose CA := cb (F k) (p x0) r.
pose CB := cb (F l) (q x0) r.
have A_CA : A `<=` CA by move=> x hx; exact: ltW hx.
have B_CB : B `<=` CB by move=> x hx; exact: ltW hx.
have factor C D phi psi compact_C C_A s_phi c_phi off_phi compact_D D_B s_psi c_psi off_psi positive_psi :=
  @tests C D phi psi (radon_value L phi) compact_C C_A s_phi c_phi off_phi compact_D D_B s_psi c_psi off_psi
    positive_psi (@radon_value_integral R (F k) L (@euclidean_lebesgue_is_measure R k) normal_radon_L phi c_phi).
have rectangles := @menne_flat_layer_compact_rectangle_mass R k l (k+l) mu nu p q A B K measure_mu radon_mu
  compact_K normal_radon_L measure_nu radon_nu cp cq covers CA CB open_A open_B
  (closed_coordinate_ball _ _ _) (closed_coordinate_ball _ _ _) A_CA B_CB factor.
have densities z := @menne_flat_layer_rectangle_density R k l mu nu p q A B
  measure_mu measure_nu radon_nu squares rectangles z open_A open_B.
pose C := cb (F k) (p x0) (r/2).
have C_A : C `<=` A by move=> x hx; exact: le_lt_trans hx half_inside.
have positive_C : (0 < L C)%E.
  rewrite (@euclidean_closed_ball_normalized_volume R k (p x0) (r/2) (ltW r_half0)) lte_fin.
  exact: (@metric_ball_density_denominator_positive R k (r/2) r_half0).
have [closed_atoms concentration] := @menne_flat_layer_open_concentration R k l mu nu p q
  measure_mu measure_nu radon_nu C B open_B positive_C
  (fun z hz => densities z (C_A _ hz))
  (fun D c_D D_B => @rectangles C D (closed_coordinate_ball _ _ _) c_D C_A D_B)
  (menne_integral_density_positive_natural integral_V).
by exists nu; split=> //; split.
Qed.

End FlatLayerLocalProduct.
