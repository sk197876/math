(** Menne (2010), proof of Lemma 3.15(6), pp. 397–398.
    Compare the distance to the horizontal planes over the atoms of
    S with the matching distance on a full fibre and the transverse
    displacement of a nearby point. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  CoveringFamilyUP MeasureSupport MetricSetDistanceUP.
From Menne2010 Require Import MultiplePoints MatchingMetric MatchingAtomDistance
  ApproximationStatement Approximation315PlaneSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PlaneDistance.
Variables (R : realType) (n m Q : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n+m))).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R m)).
Variables (p : Hom (R_n R (n+m)) (R_n R n)) (q : Hom (R_n R (n+m)) (R_n R m)).
Variable join : Y -> Z -> X.
Hypotheses (split_p : forall a b, p (join a b) = a) (split_q : forall a b, q (join a b) = b)
  (join_cancel : forall x : X, join (p x) (q x) = x)
  (horizontal_isometry : forall b (a a' : Y), mdist (join a b) (join a' b) = mdist a a')
  (vertical_isometry : forall a (b b' : Z), mdist (join a b) (join a b') = mdist b b').
Variables (F S : menne_multiple_point_space Z Q) (d : X -> R).
Hypothesis distance : is_metric_set_distance (measure_support (menne_qvalued_plane q S)) d.

(** The coordinate version of the distance estimate in (i).
    Setting the nearby point equal to the original point gives the
    pointwise bound on a full fibre used in (I). *)
Lemma menne_3_15_plane_distance (x x' : X) :
  menne_qpoint_support F (q x' : Z) ->
  d x <= mdist (q x : Z) (q x') + menne_matching_distance F S.
Proof.
move=> atom.
have [b S_b close] := menne_matching_atom_distance S atom.
pose z := join (p x) b.
have Sz : menne_qpoint_support S (q z : Z) by rewrite /z split_q.
have in_P := @menne_qvalued_plane_atom_support R n m Q p q join split_p split_q
  join_cancel horizontal_isometry S z Sz.
apply: le_trans (@metric_set_distance_lower R X _ d distance x z in_P) _.
have dist_eq : mdist x z = mdist (q x : Z) b.
  by rewrite /z -{1}(join_cancel x) vertical_isometry.
rewrite dist_eq.
exact: le_trans (metric_triangle (q x : Z) (q x') b) (lerD (lexx _) close).
Qed.

End PlaneDistance.
