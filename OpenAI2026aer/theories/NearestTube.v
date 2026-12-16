(** OpenAI (2026), Lemma 2.3, blueprint lt:new-nearest.
    Nearest point projection on the open tube of st:setting. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerNearestUP HilbertFormCompactness RealNormUP
  NormDifferentialUP NormClassOneUP NormRegularity NormMetric NormMetricScaleContinuity
  MetricSubsetBackground EuclideanBundleUP EuclideanBlockLinearMaps EuclideanSubmanifoldUP
  TangentConeUP NormalConeUP FiniteCoordinates NormFiniteLinearBound NormClassZeroComposition
  NormClassOneFiniteAssembly NormRegularityOperations NormBoundedLinearTopology.
From Federer1959 Require Import NearestPointDisplacements NearestPointNormal NearestPointContinuity
  NearestPointNormalGraph.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightNormalGraphClass
  ShapeOperatorContraction NormalBundleAddition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NearestTube.
Variables (R : realType) (n m : nat).
Local Notation V := (R_n R n).
Local Notation Z := (R_n R (n+n)).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation X := (inner_metric_space hB).
Local Notation XZ := (inner_metric_space (@euclidean_inner_productP R (n+n))).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R (n+n))).
Local Notation GZ := (inner_norm_real_norm (@euclidean_inner_productP R (n+n))).
Local Notation pi := (@federer1959_nearest_point R n).
Local Notation Unp := (@federer1959_unp R n).
Local Notation F := (@euclidean_first_block_map R n n).
Local Notation Q := (@euclidean_last_block_map R n n).
Local Notation Tan M z := (norm_tangent_cone N M z).
Local Notation Nor M z := (inner_normal_cone N B M z).
Local Notation sf := (@mk2_second_fundamental_form_norm R n).

Variables (S U : set X) (k : R).
Local Notation C := (closure S).
Local Notation p := (pi C).
Local Notation g := (@federer1959_nearest_normal_graph R n C).

(** Source for [aer_nearest_tube]: blueprint st:setting,
    eq:st:manifold to eq:st:thin. Only class two of the centre and
    the bound on its second fundamental form enter the class one
    assertion. *)
Record aer_nearest_tube : Prop := {
  aer_tube_manifold : @is_euclidean_submanifold R n m 2 S;
  aer_tube_curvature : 0 <= k;
  aer_tube_form : forall y, S y -> forall b,
    @is_local_second_fundamental_form R n S y b ->
    (sf (Tan S y) b <= k%:E)%E;
  aer_tube_open : open U;
  aer_tube_unique : U `<=` Unp C;
  aer_tube_range : forall q, U q -> S (p q);
  aer_tube_thin : forall q, U q -> 2*k*N (q-p q) <= 1
}.

Hypothesis tube : aer_nearest_tube.

(** Source for [aer_tube_normal]: blueprint lt:new-nearest,
    item:lt:np:normal. By Federer (1959), 4.8(2), a nearest
    displacement for S belongs to its normal cone. *)
Lemma aer_tube_normal q : U q -> Nor S (p q) (q-p q).
Proof.
move=> uq; apply: federer1959_nearest_point_normal.
split; first exact (aer_tube_range tube uq).
move=> y sy.
have close := (federer1959_nearest_point_specification (aer_tube_unique tube uq)).1.
exact (inner_nearest_minimal_law close (subset_closure sy)).
Qed.

(** Source for [aer_tube_graph_continuous]: blueprint lt:new-nearest,
    item:lt:np:class. Restrict the continuous normal graph of the
    closure to U, using Federer (1959), 4.8(4), (13). *)
Lemma aer_tube_graph_continuous : norm_class_zero N NZ U g.
Proof.
move=> q uq; split.
- exact: (norm_domain_interior_neighbourhood GN U q).2
    (open_nbhs_nbhs (conj (aer_tube_open tube) uq)).
move=> e e0.
have ne : C !=set0 by exists (p q); exact: subset_closure (aer_tube_range tube uq).
have con := @federer1959_nearest_normal_graph_continuous R n C (@closed_closure X S) ne.
pose a : @metric_subset R X (Unp C) := exist _ q (mem_set (aer_tube_unique tube uq)).
have ball : nbhs (g q : XZ) [set y | mdist (g q : XZ) y < e].
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP (g q : XZ) _)).
  by exists e.
have [r r0 small] := proj1 (metricType_numDomainType.nbhs_mdistP a _) (con a _ ball).
exists r; split=> // w uw wr.
pose b : @metric_subset R X (Unp C) := exist _ (q+w) (mem_set (aer_tube_unique tube uw)).
have ab : mdist a b < r.
  change (is_true (N (q-(q+w)) < r)).
  by rewrite opprD addrA subrr add0r inner_normN.
have near := small b ab.
change (is_true (NZ (g q-g (q+w)) < e)) in near.
by rewrite (real_seminorm_subtract GZ.1).
Qed.

(** Source for [aer_tube_graph_class_one]: blueprint lt:new-nearest,
    item:lt:np:class. Invert addition on the normal bundle as in
    Kolasiński, Lemma 4.4. The base point of this section belongs
    to S even when S is not closed. *)
Lemma aer_tube_graph_class_one : norm_class GN GZ U g 1%N.
Proof.
apply: (@mk2_height_normal_graph_class_one R n m S U g (aer_tube_manifold tube)).
- exact: aer_tube_graph_continuous.
- move=> q uq; rewrite /euclidean_normal_bundle.
  have [-> ->] := federer1959_nearest_normal_graph_blocks C q.
  exact: conj (aer_tube_range tube uq) (aer_tube_normal uq).
- move=> q _; rewrite /mk2_normal_bundle_addition hom_addE.
  exact: federer1959_nearest_normal_graph_adds.
move=> q uq b.
have [-> ->] := federer1959_nearest_normal_graph_blocks C q.
move=> form.
have bound := aer_tube_form tube (aer_tube_range tube uq) form.
apply: le_lt_trans (lee_wpmul2r _ bound) _.
- by rewrite lee_fin inner_norm_nonnegative.
rewrite -EFinM lte_fin; have thin := aer_tube_thin tube uq; by lra.
Qed.

(** Source for [aer_nearest_class_one]: blueprint lt:new-nearest,
    item:lt:np:class. Take the two components of the normal graph. *)
Theorem aer_nearest_class_one :
  norm_class GN GN U p 1%N /\ norm_class GN GN U (fun q => q-p q) 1%N.
Proof.
have graph := (@norm_class_firstP R V Z N NZ GN GZ U g).1 aer_tube_graph_class_one.
have bounded (L : Hom Z V) := @norm_finite_linear_bounded R Z V NZ N GZ GN
  (n+n) (@coordinate_basis R (n+n)) (@coordinate_basisP R (n+n)) L.
have part (L : Hom Z V) := (@norm_class_firstP R V V N N GN GN U (fun q => L (g q))).2
  (@norm_class_one_bounded_postcompose R V Z V N NZ N GN GZ GN U g L (bounded L) graph).
split; apply: norm_class_domain_agreement.
- by move=> q _; exact: (federer1959_nearest_normal_graph_blocks C q).1.
- exact: part F.
- by move=> q _; exact: (federer1959_nearest_normal_graph_blocks C q).2.
- exact: part Q.
Qed.
End NearestTube.
