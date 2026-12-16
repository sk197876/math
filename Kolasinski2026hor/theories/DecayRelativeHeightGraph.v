(** Kolasiński, Lemma 9.21. Use the actual comparison graph
    over the closed base ball in Menne (2012), 5.7(8). The distance
    on each fibre is the vertical error from the graph. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanRectangularAdjoint CoveringFamilyUP MetricClosedBalls MetricSetDistanceUP RealMetricBackground.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import ApproximationStatement MultiplePoints MatchingMetric MatchingAtomDistance.
From Menne2012 Require Import ProjectionPairGeometry Lemma57HeightStatement.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayRelativeHeightGraph.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation M := (menne_multiple_point_space (X l) Q).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (s : R) (h : \bar R) (A : set (X k)) (f : X k -> M) (v : X k -> X l).
Local Notation D := (@metric_closed_ball R (X k) (0:X k) s).
Local Notation chart := (fun x : X k => (j x+i (v x):X n)).
Local Notation P := (chart @` D).
Local Notation C := (menne_cylinder T (j (0:X k)) s h).
Local Notation vert := (fun z : X n => (N l (q z-v (p z)) : real_line_metric R)).

Theorem mk2_9_21_relative_height_on_comparison_graph :
  (0 < Q)%N -> 0 < s -> mk2_8_2_projections T p q ->
  (forall x y, D x -> D y -> mdist (v x) (v y) <= mdist x y) ->
  [ /\ (exists z, P z), P `<=` menne_cylinder T (j (0:X k)) s +oo%E,
    @menne2012_5_7_8_comparison_transport R k l p q D P,
    @menne2012_5_7_8_fibre_distance R k l p q C P vert &
    exists a : X k -> real_line_metric R,
      @menne2012_5_7_8_relative_height R k l Q j f i (D `&` A) vert a /\
      (forall x, 0 <= a x <= menne_matching_distance (f x) (menne_repeated_point Q (v x))) ].
Proof.
move=> Q0 s0 frame lip.
have [_ [_ [_ [_ [pj [qi [pi0 [qj0 _]]]]]]]] := mk2_9_2_comparison_frame frame.
have p_chart x : p (chart x) = x by rewrite (linD (hom_linear p)) pj pi0 addr0.
have q_chart x : q (chart x) = v x by rewrite (linD (hom_linear q)) qi qj0 add0r.
have p_lift x y : p (j x+i y) = x by rewrite (linD (hom_linear p)) pj pi0 addr0.
have q_lift x y : q (j x+i y) = y by rewrite (linD (hom_linear q)) qi qj0 add0r.
have cyl z top : menne_cylinder T (j (0:X k)) s top z <-> D (p z) /\ ((N l (q z))%:E <= top)%E.
  rewrite (@menne_cylinder_projections R k l T p q (mk2_8_2_projections_menne frame)).
  by rewrite (lin0 (hom_linear j)) subr0 /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
split.
- exists (chart 0); exists 0; last by [].
  change (mdist (0:X k) 0 <= s); by rewrite mdistxx ltW.
- move=> z [x Dx <-]; apply/(cyl _ _).
  by rewrite p_chart leey.
- move=> z [y Dy <-] x Dx.
  exists (chart x); split; first by exists x.
  by rewrite !p_chart !q_chart; split; last exact: lip x y Dx Dy.
- move=> z /cyl [pz_in _].
  exists (fun y : X l => mdist y (v (p z))); split; last by rewrite inner_metric_distanceE.
  have on_fibre : [set (q w : X l) | w in P `&` [set w | p w = p z]] = [set v (p z)].
    apply/seteqP; split=> [y [w [[x Dx <-] over] <-]|y ->].
    + change (p (chart x) = p z) in over.
      by rewrite p_chart in over; rewrite /mkset q_chart over.
    exists (chart (p z)); last by rewrite q_chart.
    split; first by exists (p z).
    exact: p_chart.
  rewrite on_fibre; constructor.
  + by move=> y a ->.
  move=> y a bound; exact: bound _ erefl.
have maximum x : exists y, menne_qpoint_support (f x) y /\
  forall z, menne_qpoint_support (f x) z -> mdist z (v x) <= mdist y (v x).
  have [a <-] := menne_qpoint_tuple_exists (f x).
  pose value u := mdist (tnth a u) (v x).
  have [u _ upper] := @real_arg_maxP R _ (Ordinal Q0) predT value isT (fun u _ => num_real _).
  exists (tnth a u); split; first by apply/menne_qpoint_supportE; exact: mem_tnth.
  by move=> z /menne_qpoint_supportE/tnthP [w ->]; exact: upper w isT.
have [y maximum_y] := choice maximum.
pose a x := (mdist (y x) (v x) : real_line_metric R).
exists a; split.
- move=> x _; split.
  + by move=> z atom; rewrite !p_lift !q_lift -inner_metric_distanceE; exact: (maximum_y x).2 z atom.
  exists (y x); first exact: (maximum_y x).1.
  by rewrite p_lift q_lift /a -inner_metric_distanceE.
move=> x.
have [z atom bound] := menne_matching_atom_distance (menne_repeated_point Q (v x)) (maximum_y x).1.
have z_v : z = v x.
  by move: atom; rewrite /menne_repeated_point=> /menne_qpoint_supportE/tnthP [u ->]; rewrite tnth_mktuple.
by rewrite z_v in bound; rewrite /a mdist_ge0 bound.
Qed.

End DecayRelativeHeightGraph.
