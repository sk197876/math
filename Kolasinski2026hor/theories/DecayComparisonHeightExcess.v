(** Kolasiński, Lemma 9.14. A point above the base of the
    comparison graph can use the point of that graph on the
    same fibre. Its vertical error bounds the distance to the
    graph, and the two normalisations agree. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom Bilinear InnerMetric InnerNorm
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureUP OrthogonalMaps.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalIntegralDensity.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements.
From MK2 Require Import HeightCylinderGeometry Section8LemmaSetting DecayExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHeightExcess.
Variables (R : realType) (k l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation n := (k+l)%N.
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (U : set (X n)) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (j : Hom (E k) (E n)) (i : Hom (E l) (E n)) (s : R).
Variables (v vtilde : E k -> E l).
Local Notation A := (@metric_open_ball R (X k) (0:X k) (4*s)).
Local Notation M := ((fun y : X k => (j y+i (vtilde y) : X n)) @` setT).

Theorem mk2_9_14_comparison_height_excess :
  0 < s -> allard_local_varifold V -> mk2_8_2_projections T p q ->
  is_orthogonal_map (@euclidean_inner_product R l) (@euclidean_inner_product R n) (hom_as_linear i) ->
  (forall z, z = j (p z)+i (q z)) ->
  (forall y, N k y <= 3*s/2 -> vtilde y = v y) ->
  (@mk2_9_8_beta R k l U T (0%R:X n) s V M <= @mk2_9_8_phi R k l U T (0%R:X n) s V p q A v)%E.
Proof.
move=> s0 is_V frame is_i split_z agree.
pose D := @mk2_9_8_nearest_cylinder R k l U T (0:X n) s M.
have projected z : D z -> N k (p z) <= s.
  move=> [[_ [near _]] _].
  by move: near; rewrite subr0 (mk2_8_2_projections_norms frame z).1.
have included : D `<=` @mk2_9_8_graph_cylinder R k l U T (0:X n) s p A.
  move=> z Dz; split; first exact Dz.1.
  change (is_true (mdist (0 : X k) (p z) < 4*s)).
  rewrite inner_metric_distanceE sub0r inner_normN.
  apply: le_lt_trans (projected z Dz) _; lra.
apply: (@mk2_9_14_beta_le_phi R k l U T (0:X n) s V p q A v M
  (local_varifold_weight_is_measure is_V) s0 included).
move=> z Dz.
have near : N k (p z) <= 3*s/2 by apply: le_trans (projected z Dz) _; lra.
pose w := j (p z)+i (v (p z)).
have Mw : M w by exists (p z); last by rewrite agree.
apply: le_trans (federer1959_distance_upper z Mw) _.
have difference : z-w = i (q z-v (p z)).
  by rewrite {1}(split_z z) /w opprD addrACA addrN add0r -(linB (hom_linear i)).
by rewrite difference (orthogonal_map_norm (IP l) (IP n) is_i).
Qed.

End ComparisonHeightExcess.
