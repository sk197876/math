(** Federer (1959), 4.8(13), pp. 435–436 and 440. The map
    x -> (nearest(x), x-nearest(x)) is a homeomorphism onto
    its image in the normal bundle. Addition is its inverse. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormMetricContinuity NormMetricSubtractContinuity
  InnerNearestUP EuclideanBundleUP EuclideanBlockCoordinates EuclideanBlockLinearMaps
  MetricSubsetBackground MetricSubsetCorestriction ContinuousCommonPair HomeomorphismUP.
From Federer1959 Require Import NearestPointDisplacements NearestPointNormal.
From Federer1959 Require Import NearestPointContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NearestPointNormalGraph.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation F := (inner_metric_space (@euclidean_inner_productP R (n+n))).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Unp := (@federer1959_unp R n).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation first := (@euclidean_first_block_map R n n).
Local Notation last := (@euclidean_last_block_map R n n).
Local Notation join := (@euclidean_block_join R n n).

Definition federer1959_nearest_normal_graph (A : set E) (x : E) : F :=
  join (npp A x,x-npp A x).

Lemma federer1959_nearest_normal_graph_blocks (A : set E) (x : E) :
  first (federer1959_nearest_normal_graph A x) = npp A x /\
  last (federer1959_nearest_normal_graph A x) = x-npp A x.
Proof.
have h := @euclidean_block_joinK R n n (npp A x,x-npp A x).
exact (conj (congr1 fst h) (congr1 snd h)).
Qed.

Lemma federer1959_nearest_normal_graph_adds (A : set E) (x : E) :
  first (federer1959_nearest_normal_graph A x) + last (federer1959_nearest_normal_graph A x) = x.
Proof.
have [-> ->] := federer1959_nearest_normal_graph_blocks A x.
by rewrite addrC subrK.
Qed.

Lemma federer1959_nearest_normal_graph_member (A : set E) (x : E) :
  Unp A x -> @euclidean_normal_bundle R n A (federer1959_nearest_normal_graph A x).
Proof.
move=> hx; have h := (federer1959_nearest_point_specification hx).1.
rewrite /euclidean_normal_bundle.
have [-> ->] := federer1959_nearest_normal_graph_blocks A x.
exact (conj (inner_nearest_member_law h) (federer1959_nearest_point_normal h)).
Qed.

Lemma federer1959_nearest_normal_graph_continuous (A : set E) :
  closed A -> A !=set0 -> continuous (fun x : @metric_subset R E (Unp A) =>
    federer1959_nearest_normal_graph A (val x)).
Proof.
move=> hC hA.
pose ev (x : @metric_subset R E (Unp A)) : E := val x.
pose p x := npp A (ev x).
have he : continuous ev := @metric_subset_inclusion_continuous R E (Unp A).
have hp : continuous p := federer1959_4_8_4_nearest_point_continuous hC hA.
have hp' : continuous (fun x=> ev x - p x : E).
  move=> x; exact (continuous_comp (@continuous_common_domain_pair _ _ _ _ _ he hp x)
    (@real_norm_metric_subtract_continuous R E _ hN (ev x,p x))).
move=> x; exact (continuous_comp (@continuous_common_domain_pair _ _ _ _ _ hp hp' x)
  (@euclidean_block_join_continuous R n n (p x,ev x-p x))).
Qed.

Theorem federer1959_4_8_13_nearest_normal_graph (A : set E) :
  closed A -> A !=set0 ->
  exists h : @metric_subset R E (Unp A) -> @metric_subset R F
    ((federer1959_nearest_normal_graph A) @` (Unp A)),
    is_homeomorphism h /\
    forall x, val (h x) = federer1959_nearest_normal_graph A (val x).
Proof.
move=> hC hA.
pose G := (federer1959_nearest_normal_graph A) @` (Unp A).
pose f (x : @metric_subset R E (Unp A)) : F := federer1959_nearest_normal_graph A (val x).
have hf x : G (f x) by exists (val x); [exact: set_valP|].
pose g (z : @metric_subset R F G) : E := first (val z)+last (val z).
have hg z : Unp A (g z).
  have [x hx hxz] := set_valP z.
  by rewrite /g -hxz federer1959_nearest_normal_graph_adds.
pose h := @metric_subset_corestriction R F (@metric_subset R E (Unp A)) G f hf.
pose k := @metric_subset_corestriction R E (@metric_subset R F G) (Unp A) g hg.
have hfC : continuous f := federer1959_nearest_normal_graph_continuous hC hA.
have hgC : continuous g.
  have hi : continuous (fun z : @metric_subset R F G => (val z : F)) := @metric_subset_inclusion_continuous R F G.
  have hsp := @euclidean_block_split_continuous R n n.
  move=> z; exact (continuous_comp (continuous_comp (hi z) (hsp (val z)))
    (@real_norm_metric_add_continuous R E _ hN (first (val z),last (val z)))).
exists h; split; last by [].
exists k; constructor.
- exact: metric_subset_corestriction_continuous hfC.
- exact: metric_subset_corestriction_continuous hgC.
- move=> x; apply: val_inj.
  exact: federer1959_nearest_normal_graph_adds.
- move=> z; apply: val_inj.
  have [x hx hxz] := set_valP z.
  change (federer1959_nearest_normal_graph A (g z) = val z).
  by rewrite /g -hxz federer1959_nearest_normal_graph_adds.
Qed.
End NearestPointNormalGraph.
