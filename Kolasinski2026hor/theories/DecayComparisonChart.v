(** MK2, proof of Lemma 9.13. The open graph of the comparison
    solution is a single smooth chart with inverse given by the
    base projection. The chart tangent projector is smooth on
    the whole inverse image of the parameter domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormRegularityOperations NormCoordinateSystemUP NormFiniteLinearBound
  FiniteCoordinates NormBoundedLinearTopology EuclideanHomInnerCharts TangentConeUP.
From Allard Require Import AllardOrthogonalProjectors AllardSubmanifoldCharts AllardSubmanifoldProjector.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonChart.
Variables (R : realType) (n k : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X d := (real_norm_metric_space (hN d)).
Variables (A : set (E k)) (p : Hom (E n) (E k)) (w : E k -> E n).
Local Notation M := (w @` A).
Local Notation U := (p @^-1` A).

Lemma mk2_9_13_comparison_graph_open_chart a :
  norm_class_all_orders (hN k) (hN n) A w ->
  (forall x, A x -> p (w x) = x) -> M a ->
  @is_submanifold_chart R n k M a U A p w.
Proof.
move=> smooth section at_a.
have M_U : M `<=` U.
  move=> _ [x Ax <-]; by change (A (p (w x))); rewrite section.
have bounded := @norm_finite_linear_bounded R (E n) (E k) (N n) (N k) (hN n) (hN k)
  n _ (@coordinate_basisP R n) p.
have continuous_p := @norm_bounded_linear_continuous R (E n) (E k) (N n) (N k) (hN n) (hN k) p bounded.
have open_A : @open (X k) A := norm_class_domain_open (smooth 0%N).
have open_U : @open (X n) U := (continuousP (p : X n -> X k)).1 continuous_p _ open_A.
have interior x : U x -> norm_domain_interior (N n) U x.
  by move=> Ux; apply: (norm_domain_interior_neighbourhood (hN n) U x).2;
    exact: open_nbhs_nbhs (conj open_U Ux).
constructor; first exact: M_U.
move=> j; constructor.
- exact: (@norm_class_linear R (E n) (E k) (N n) (N k) (hN n) (hN k) U p j interior bounded).
- exact: smooth.
- by move=> x.
- apply/seteqP; split=> x.
  + by move=> Mx; split; last exact: M_U.
  + by move=> [].
- exact: section.
Qed.

Theorem mk2_9_13_comparison_graph_smooth_tangent_projector a :
  norm_class_all_orders (hN k) (hN n) A w ->
  (forall x, A x -> p (w x) = x) -> M a ->
  exists (Dw : E k -> Hom (E k) (E n)) (T : E n -> Hom (E n) (E n)),
    [ /\ (forall x, A x -> has_norm_differential (N k) (N n) A w x (Dw x)),
      norm_class_all_orders (hN n) (inner_norm_real_norm (@euclidean_hom_inner_productP R n n)) U T &
      forall x, M x ->
      is_orthogonal_projector (IP n) (@coordinate_basisP R n) k (T x) /\
      forall z, (exists y, T x y = z) <-> norm_tangent_cone (N n) M x z ].
Proof.
move=> smooth section at_a.
have chart := mk2_9_13_comparison_graph_open_chart smooth section at_a.
have [Dw [T [diff_Dw smooth_T property]]] := submanifold_chart_tangent_projector_smooth chart.
exists Dw, T; split=> // x Mx.
have in_U : U x.
  move: Mx=> [y Ay <-]; by change (A (p (w y))); rewrite section.
have [projector range_T _] := property x Mx in_U.
by split.
Qed.

End DecayComparisonChart.
