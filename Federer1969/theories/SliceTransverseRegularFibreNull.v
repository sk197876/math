(** Federer (1969), 4.3.11, pp. 448–449: the transverse fibre of a
    boundary stratum has one fewer dimension than the slice. In a
    parameter domain the rank hypothesis is exactly the regular-level
    criterion in 3.1.19(2), p. 231. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormRegularity
  NormRegularityOperations NormClassOneUP NormClassOneRestriction RankThresholdOpen
  LinearRankUP LinearRankAtLeast LinearSurjectiveRank GrassmannAbbreviations
  EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness FiniteCoordinates
  EuclideanSubmanifoldUP SubmanifoldChartsUP SubmanifoldLevelStraightening
  SubmanifoldCountablyRectifiable CountablyRectifiableHigherDegreeNull HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.

Section RegularFibre.
Variable R : realType.
Variables n k : nat.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation X := (E (n+k)).
Local Notation Y := (E n).
Variables (A : set X) (f : X -> Y) (D : X -> Hom X Y) (z : Y).
Hypotheses (hf : norm_class (hN (n+k)) (hN n) A f 1%N)
  (hD : is_norm_class_one_field (N (n+k)) (N n) A f D).
Local Notation S := (A `&` [set x | f x = z]).
Hypothesis hRank : forall x, S x -> has_linear_rank (D x) n.

(** Source for [slice_transverse_regular_fibre_submanifold]: the
    dimension of the stratum fibre in Federer 4.3.11, p. 449,
    obtained by the rank neighbourhood of 3.1.18, p. 229, and
    the regular-level theorem of 3.1.19, p. 231. *)
Lemma slice_transverse_regular_fibre_submanifold :
  @is_euclidean_submanifold R (n+k) k 1%N S.
Proof.
apply: (@regular_level_charts_submanifold R (n+k) k 1%N S (leqnn 1)).
move=> b hb.
pose W := [set x | A x /\ linear_rank_at_least (D x) n].
have hA x : A x -> norm_domain_interior (N (n+k)) A x.
  by move=> hx; exact: (norm_class_continuous hf hx).1.
have hW x : W x -> norm_domain_interior (N (n+k)) W x.
  move=> [hx hxrank].
  change (norm_domain_interior (N (n+k)) (fun u=>A u /\ linear_rank_at_least (D u) n) x).
  exact (@rank_threshold_interior R X Y (N (n+k)) (@euclidean_inner_product R (n+k))
    (@euclidean_inner_product R n) (@euclidean_inner_productP R (n+k))
    (@euclidean_inner_productP R n) (n+k) (@coordinate_basis R (n+k))
    (@coordinate_basisP R (n+k)) erefl A D hA (norm_class_one_continuity hD) x n hx hxrank).
have hWA : W `<=` A by move=> x [].
have hAW x : S x -> W x.
  move=> hx; split; first exact: hx.1.
  exact: (linear_rank_at_leastP n (@hRank x hx)).2 (leqnn n).
have hFR := @norm_class_open_restriction R X Y (N (n+k)) (N n)
  (hN (n+k)) (hN n) A W f 1%N hWA hW hf.
have hDR := @norm_class_one_field_open_restriction R X Y (N (n+k)) (N n)
  A W f D hWA hW hD.
exists n,W,f,D; split; first exact: hW b (hAW b hb).
split; first exact: leq_addl n k.
rewrite addnK; split; first exact: leqnn n.
split=> //; split=> //; split.
- apply/seteqP; split=> x.
  + move=> [hx hw]; split=> //; by rewrite hb.2; exact: hx.2.
  + move=> [hw hfx]; split=> //; split; first exact: hWA x hw.
    exact: eq_trans hfx hb.2.
- move=> x hx; exact: (@linear_rank_from_full_threshold R X Y n
    (@coordinate_basis R n) (@coordinate_basisP R n) (D x) hx.2).
Qed.

(** Source for [slice_transverse_regular_fibre_null]: pass from the
    regular fibre to nullity in strictly larger dimension as in 4.3.11,
    p. 449, using 3.2.14, pp. 251–252, and 2.10.2(1), p. 171. *)
Theorem slice_transverse_regular_fibre_null q : (k < q)%N ->
  @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R (n+k))) q S = 0%E.
Proof.
move=> hkq.
apply: (@countably_rectifiable_higher_degree_null R (n+k) k q S hkq).
exact: (@submanifold_countably_rectifiable R (n+k) k 1%N S (leqnn 1)
  slice_transverse_regular_fibre_submanifold).
Qed.
End RegularFibre.
