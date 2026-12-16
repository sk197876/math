(** Menne (2012), proof of Lemma 5.7(8), pp. 32–34.
    In orthogonal coordinates the subcylinder has base the
    ball centred at c and transverse centre zero. The graph
    assertion of 3.14(5) puts its selected atoms in that
    subcylinder, and transfers their distance bounds to the
    corresponding points of the original varifold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom CoveringFamilyUP MetricClosedBalls LipschitzUP RealMetricBackground.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement.
From Menne2012 Require Import ProjectionPairGeometry Lemma57Geometry
  Lemma57HeightStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonCylinder.
Variables (R : realType) (m k Q : nat).
Local Notation IP k := (@euclidean_inner_productP R k).
Local Notation E := (R_n R (m+k)).
Local Notation X := (inner_metric_space (IP (m+k))).
Local Notation Y := (inner_metric_space (IP m)).
Local Notation Z := (inner_metric_space (IP k)).
Variables (T : projection_grassmann R (m+k) m)
  (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Hypothesis projections : menne_3_14_projections T p q.
Variables (j : Hom (R_n R m) E) (jperp : Hom (R_n R k) E).
Hypothesis pj : forall y, p (j y) = y.
Hypothesis qj : forall y, q (j y) = 0.
Hypothesis pk : forall z, p (jperp z) = 0.
Hypothesis qk : forall z, q (jperp z) = z.
Hypothesis nj : forall y, inner_norm (IP (m+k)) (j y) = inner_norm (IP m) y.
Hypothesis nk : forall z, inner_norm (IP (m+k)) (jperp z) = inner_norm (IP k) z.
Hypothesis inverse : forall z : X, j (p z)+jperp (q z) = z.
Local Notation join y z := ((j y+jperp z) : X).

Lemma menne2012_5_7_8_horizontal_distance z (y u : Y) :
  mdist (join y z) (join u z) = mdist y u.
Proof.
by rewrite !inner_metric_distanceE opprD addrACA subrr addr0 -linearB /= nj.
Qed.

Lemma menne2012_5_7_8_vertical_distance y (z v : Z) :
  mdist (join y z) (join y v) = mdist z v.
Proof.
by rewrite !inner_metric_distanceE opprD addrACA subrr add0r -linearB /= nk.
Qed.

Lemma menne2012_5_7_8_distance_split (x y : X) :
  (mdist x y)^+2 = (mdist (p x : Y) (p y))^+2 + (mdist (q x : Z) (q y))^+2.
Proof.
rewrite !inner_metric_distanceE -!linearB.
by have [_ _ h] := menne_projection_norms projections (x-y).
Qed.

Variables (c : Y) (rho : R) (h : \bar R).
Local Notation base := (metric_closed_ball c rho).
Local Notation C := (menne_cylinder T (j c) rho h).

Lemma menne2012_5_7_8_cylinder_coordinates (x : X) :
  C x <-> base (p x) /\ ((inner_norm (IP k) (q x))%:E <= h)%E.
Proof.
rewrite (menne_cylinder_projections projections) !linearB /= pj qj subr0.
change (inner_norm (IP m) (p x-c) <= rho /\ ((inner_norm (IP k) (q x))%:E <= h)%E
  <-> mdist c (p x : Y) <= rho /\ ((inner_norm (IP k) (q x))%:E <= h)%E).
by rewrite inner_metric_distanceE (euclidean_normB c (p x)).
Qed.

Variables (X1 : set Y) (H : set X) (f : Y -> menne_multiple_point_space Z Q).
Local Notation F := (base `&` X1).

Lemma menne2012_5_7_8_atoms_in_cylinder :
  (forall z, H z -> ((inner_norm (IP k) (q z))%:E <= h)%E) ->
  [set (p z, q z) | z in H `&` ((p : X -> Y) @^-1` X1)] = menne_qvalued_graph X1 f ->
  forall y z, F y -> menne_qpoint_support (f y) z -> C (join y z).
Proof.
move=> height graph y z [by' hy] atom.
have yz : menne_qvalued_graph X1 f (y, z) by split.
rewrite -graph in yz.
have [x [Hx _] xy] := yz.
have px : p x = y := congr1 fst xy.
have qx : q x = z := congr1 snd xy.
have -> : join y z = x by rewrite -px -qx inverse.
apply/(menne2012_5_7_8_cylinder_coordinates x); split; first by rewrite px.
exact: height x Hx.
Qed.

Lemma menne2012_5_7_8_graph_height (d : X -> R) (g : Y -> R) :
  [set (p z, q z) | z in H `&` ((p : X -> Y) @^-1` X1)] = menne_qvalued_graph X1 f ->
  menne2012_5_7_8_relative_height j f jperp F d g ->
  forall x, (H `&` C) x -> F (p x) -> d x <= g (p x).
Proof.
move=> graph heights x [Hx _] Fx.
have hx : menne_qvalued_graph X1 f (p x, q x).
  rewrite -graph; exists x=> //; exact: (conj Hx Fx.2).
by rewrite -{1}(inverse x); exact: (heights (p x) Fx).1 (q x) hx.2.
Qed.

End ComparisonCylinder.
