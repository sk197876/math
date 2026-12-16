(** Menne (2010), proof of 3.1, p. 379.
    In the orthogonal coordinates at the fixed
    tangent plane, choose product neighbourhoods
    inside a compact subset of the original domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormMetricScaleContinuity Hom
  EuclideanBlockCoordinates EuclideanBlockLinear EuclideanBlockLinearMaps EuclideanMetricProduct MetricClosedBalls
  EuclideanClosedBallCompact IsotropyGroupTopology.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import FlatLayerCoordinates FlatLayerFixedBox.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerBoxes.
Variables (R : realType) (k l : nat).
Local Notation E n := (R_n R n).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation Y n := (real_norm_metric_space (inner_norm_real_norm (P n))).
Local Notation PX := (@euclidean_first_block_map R k l).
Local Notation QX := (@euclidean_last_block_map R k l).
Local Notation join := (@euclidean_block_join R k l).
Local Notation split_block := (@euclidean_block_split R k l).
Variable T : projection_grassmann R (k+l) k.
Local Notation L := (set_val T : Hom (E (k+l)) (E (k+l))).

Theorem menne_flat_layer_fixed_coordinates :
  exists F J : Hom (E (k+l)) (E (k+l)),
    let p := hom_comp PX F in
    let q := hom_comp QX F in
    [ /\ cancel F J, cancel J F,
      (forall x y : X, (mdist x y)^+2 =
        (mdist (p x : Y k) (p y : Y k))^+2 + (mdist (q x : Y l) (q y : Y l))^+2),
      (forall x : X, q x = 0 <-> L x = x) &
      [ /\ continuous (p : X -> Y k), continuous (q : X -> Y l) &
        forall y : Y k, exists v, p v = y /\ q v = 0 /\ L v = v ] ].
Proof.
have [F [J [FJ JF isometry kernel directions]]] := menne_flat_layer_coordinates T.
pose p := hom_comp PX F.
pose q := hom_comp QX F.
have Pythagoras (x y : X) :
    (mdist x y)^+2 = (mdist (p x : Y k) (p y : Y k))^+2 + (mdist (q x : Y l) (q y : Y l))^+2.
  rewrite -(isometry x y) inner_metric_distanceE !real_norm_metric_distanceE !inner_norm_sqr.
  have h (z : E (k+l)) : split_block (F z) = (p z,q z).
    by rewrite /p /q !hom_compE; reflexivity.
  have diff : F x-F y = join (p x-p y,q x-q y).
    rewrite -{1}(euclidean_block_splitK (F x)) -{1}(euclidean_block_splitK (F y)) !h
      -euclidean_block_join_difference.
    reflexivity.
  by rewrite diff euclidean_block_join_inner.
have continuous_p : continuous (p : X -> Y k).
  apply: (@metric_fixed_lipschitz_continuous R X (Y k) p 1 ler01)=> x y.
  rewrite mul1r -(ler_sqr (mdist_ge0 (p x : Y k) (p y : Y k)) (mdist_ge0 x y)) Pythagoras.
  by rewrite lerDl sqr_ge0.
have continuous_q : continuous (q : X -> Y l).
  apply: (@metric_fixed_lipschitz_continuous R X (Y l) q 1 ler01)=> x y.
  rewrite mul1r -(ler_sqr (mdist_ge0 (q x : Y l) (q y : Y l)) (mdist_ge0 x y)) Pythagoras.
  by rewrite lerDr sqr_ge0.
exists F, J; split; [exact FJ | exact JF | exact Pythagoras | |].
- by move=> x; rewrite /q hom_compE; exact: kernel.
- split; [exact continuous_p | exact continuous_q |].
  move=> y; exists (J (@euclidean_first_injection_map R k l y)).
  have [horizontal fixed_v] := directions y.
  split; first by rewrite /p hom_compE.
  split; last exact: fixed_v.
  rewrite /q hom_compE; exact: (proj2 (kernel (J (@euclidean_first_injection_map R k l y))) fixed_v).
Qed.

Theorem menne_flat_layer_coordinate_box (U : set X) (x0 : X) :
  open U -> U x0 ->
  exists F J : Hom (E (k+l)) (E (k+l)), exists r : R, exists K : set X,
    let p := hom_comp PX F in
    let q := hom_comp QX F in
    [ /\ cancel F J, cancel J F, 0 < r,
      ((forall x y : X, (mdist x y)^+2 =
        (mdist (p x : Y k) (p y : Y k))^+2 + (mdist (q x : Y l) (q y : Y l))^+2) /\
      (forall y : Y k, exists v, p v = y /\ q v = 0 /\ L v = v)) &
      [ /\ continuous (p : X -> Y k), continuous (q : X -> Y l), compact K, K `<=` U &
        forall x : X, mdist (p x0 : Y k) (p x : Y k) < r ->
          mdist (q x0 : Y l) (q x : Y l) < r -> K x ] ].
Proof.
move=> open_U in_U.
have [F [J [FJ JF Pythagoras _ [continuous_p continuous_q directions]]]] := menne_flat_layer_fixed_coordinates.
pose p := hom_comp PX F.
pose q := hom_comp QX F.
have [r [K [r0 compact_K K_U covered]]] :=
  @menne_flat_layer_fixed_coordinate_box R k l (p : X -> Y k) (q : X -> Y l) Pythagoras U x0 open_U in_U.
exists F, J, r, K; split; [exact FJ | exact JF | exact r0 | |].
- by split.
- by split.
Qed.

End FlatLayerBoxes.
