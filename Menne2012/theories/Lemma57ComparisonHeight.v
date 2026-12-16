(** Menne (2012), proof of Lemma 5.7(8), p. 33.
    The height g is the maximum of the vertical distance over the
    atoms of the multiple point. Follow an atom attaining the
    maximum through the optimal matching of two fibres. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import EuclideanInnerProduct InnerMetric CoveringFamilyUP LipschitzUP RealMetricBackground.
From Menne2010 Require Import MultiplePoints MatchingMetric MatchingAtomDistance.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHeight.
Variables (R : realType) (m k Q : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (m+k))).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation Real := (real_line_metric R).
Variable join : Y -> Z -> X.
Hypotheses (horizontal_isometry : forall z (x y : Y), mdist (join x z) (join y z) = mdist x y)
  (vertical_isometry : forall x (v w : Z), mdist (join x v) (join x w) = mdist v w).
Variables (C : set X) (D : set Y) (f : Y -> menne_multiple_point_space Z Q) (d : X -> Real).
Variable L : R.
Hypotheses (fibres : forall x z, D x -> menne_qpoint_support (f x) z -> C (join x z))
  (lip_f : is_metric_lipschitz_bound D f L)
  (lip_d : is_metric_lipschitz_bound C d (Num.sqrt 2)).

(** The attained supremum defining g and its bound in 5.7(8). *)
Theorem menne2012_5_7_8_height_lipschitz : (0 < Q)%N ->
  exists g : Y -> Real,
    (forall x, D x ->
      (forall z, menne_qpoint_support (f x) z -> d (join x z) <= g x) /\
      exists2 z, menne_qpoint_support (f x) z & d (join x z) = g x) /\
    is_metric_lipschitz_bound D g (Num.sqrt 2 * (1+L)).
Proof.
move=> Q0.
have maximum x : exists z : Z, menne_qpoint_support (f x) z /\
    forall w, menne_qpoint_support (f x) w -> d (join x w) <= d (join x z).
  have [v tuple_v] := menne_qpoint_tuple_exists (f x).
  rewrite -tuple_v.
  pose value i := d (join x (tnth v i)).
  have [i _ bound] := @real_arg_maxP R _ (Ordinal Q0) predT value isT (fun i _ => num_real _).
  exists (tnth v i); split; first by apply/menne_qpoint_supportE; exact: mem_tnth.
  by move=> w /menne_qpoint_supportE/tnthP [j ->]; exact: bound j isT.
have [w witness] := choice maximum.
pose g x := d (join x (w x)).
exists g; split.
  move=> x _; have [hx upper] := witness x; split; first exact: upper.
  by exists (w x).
have [L0 hLip] := lip_f.
have factor0 : 0 <= Num.sqrt 2 * (1+L) by rewrite mulr_ge0 ?sqrtr_ge0 ?addr_ge0 ?ler01.
split; first exact: factor0.
have compare x y : D x -> D y -> g x-g y <= Num.sqrt 2 * (1+L) * mdist x y.
  move=> Dx Dy.
  have [atom_x _] := witness x.
  have [z atom_y distance] := menne_matching_atom_distance (f y) atom_x.
  have h := lip_d.2 (join x (w x)) (join y z) (@fibres x _ Dx atom_x) (@fibres y _ Dy atom_y).
  rewrite real_line_metric_distanceE in h.
  have y_upper := (witness y).2 z atom_y.
  have difference : g x-g y <= `|d (join x (w x))-d (join y z)|.
    apply: le_trans _ (ler_norm _).
    by rewrite /g lerD2l lerN2.
  apply: le_trans difference (le_trans h _).
  rewrite -mulrA; apply: ler_wpM2l; first exact: sqrtr_ge0.
  have triangle := metric_triangle (join x (w x)) (join y (w x)) (join y z).
  rewrite horizontal_isometry vertical_isometry in triangle.
  apply: le_trans triangle _.
  rewrite mulrDl mul1r lerD2l.
  exact: le_trans distance (hLip x y Dx Dy).
move=> x y Dx Dy.
rewrite real_line_metric_distanceE; apply/ler_normlP; split.
- by rewrite opprB (metric_sym x y); exact: compare y x Dy Dx.
- exact: compare x y Dx Dy.
Qed.

End ComparisonHeight.
