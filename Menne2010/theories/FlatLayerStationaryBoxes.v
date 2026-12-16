(** Menne (2010), proof of 3.1, p. 379.
    In one fixed orthogonal chart, every point of the open
    stationary domain has a product box with the local
    density, support and slice mass of the horizontal layers. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric Hom
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanLebesgueDimensions
  MetricClosedBalls MetricDensities PartialFunctionUP MeasureUP MeasureSupport RadonMeasureUP MeasureAlmostUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardRectifiableSeries AllardRectifiableStructure AllardIntegralDensity.
From Menne2010 Require Import FlatLayerBoxes FlatLayerFixedBox FlatLayerLocalProduct FlatLayerRectangleSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerStationaryBoxes.
Variables (R : realType) (k l : nat).
Local Notation E n := (R_n R n).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation F n := (real_norm_metric_space (inner_norm_real_norm (P n))).
Local Notation PX := (@euclidean_first_block_map R k l).
Local Notation QX := (@euclidean_last_block_map R k l).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation GB := (grassmann_bundle R (k+l) k).
Variables (V : set GB -> \bar R) (T : projection_grassmann R (k+l) k).
Local Notation mu := (varifold_weight V).
Local Notation proj := (set_val T : Hom (E (k+l)) (E (k+l))).
Local Notation atoms nu := [set y : F l | exists i : nat, (0 < i)%N /\ nu [set y] = (i%:R)%:E].
Variable G : set X.

Theorem menne_flat_layer_stationary_boxes :
  is_integral_varifold V -> open G -> is_stationary_in V G ->
  measure_almost_everywhere_on V ((@grassmann_bundle_point R (k+l) k) @^-1` G)
    [set z | z.2 = T] ->
  exists F0 J0 : Hom (E (k+l)) (E (k+l)),
    let p := hom_comp PX F0 in let q := hom_comp QX F0 in
    [ /\ (cancel F0 J0 /\ cancel J0 F0),
      (forall x : X, q x = 0 <-> proj x = x),
      (continuous (p : X -> F k) /\ continuous (q : X -> F l)),
      (forall x y : X, (mdist x y)^+2 =
        (mdist (p x : F k) (p y : F k))^+2 + (mdist (q x : F l) (q y : F l))^+2) &
      forall x0 : X, G x0 ->
        exists r : R, exists K : set X, exists nu : set (F l) -> \bar R,
          let A := [set x : F k | mdist (p x0 : F k) x < r] in
          let B := [set y : F l | mdist (q x0 : F l) y < r] in
          [ /\ 0 < r, (is_measure nu /\ is_radon_measure nu),
            (compact K /\ K `<=` G /\ (p @^-1` A) `&` (q @^-1` B) `<=` K),
            (closed (atoms nu) /\ nu (B `\` atoms nu) = 0%E) &
            (forall z, A (p z) -> B (q z) ->
              partial_function_graph (metric_density k mu) z (nu [set q z]) /\
              (measure_support mu z <-> atoms nu (q z))) /\
            forall C D, compact C -> compact D -> C `<=` A -> D `<=` B ->
              mu ((p @^-1` C) `&` (q @^-1` D)) = (L C*nu D)%E ] ].
Proof.
move=> integral_V open_G stationary fixed_T.
have measure_mu := (allard_3_1 (integral_varifold_rectifiable integral_V).1).1.
have [F0 [J0 [FJ JF squares kernel [cp cq directions]]]] := menne_flat_layer_fixed_coordinates T.
pose p := hom_comp PX F0.
pose q := hom_comp QX F0.
exists F0, J0; split; [by split | exact kernel | by split | exact squares |].
move=> x0 inside_G.
have [r [K [r0 compact_K K_G covers]]] :=
  @menne_flat_layer_fixed_coordinate_box R k l (p : X -> F k) (q : X -> F l) squares G x0 open_G inside_G.
pose A := [set x : F k | mdist (p x0 : F k) x < r].
pose B := [set y : F l | mdist (q x0 : F l) y < r].
have box_K : (p @^-1` A) `&` (q @^-1` B) `<=` K.
  by move=> x [hx hy]; exact: covers x hx hy.
have [nu [measure_nu radon_nu [closed_atoms concentrated] density rectangles]] :=
  @menne_flat_layer_local_product R k l V T p q G K x0 r integral_V open_G stationary fixed_T r0
    compact_K K_G box_K cp cq squares directions.
exists r, K, nu; split; [exact r0 | by split | by split | by split |].
split; last exact: rectangles.
move=> z pz_A qz_B; split; first exact: density z pz_A qz_B.
exact: (@menne_flat_layer_rectangle_support R k l mu nu p q A B measure_mu measure_nu squares rectangles
  z (@metric_open_ball_open R (F k) (p x0) r) (@metric_open_ball_open R (F l) (q x0) r)
  pz_A qz_B closed_atoms concentrated).
Qed.

End FlatLayerStationaryBoxes.
