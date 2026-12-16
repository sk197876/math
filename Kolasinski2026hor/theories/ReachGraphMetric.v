(** MK2, Corollary 3.17, equation (reach:energy). The metric
    induced by the graph inclusion is its adjoint differential
    times its differential, and its inverse has norm at most one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities FiniteCoordinates EuclideanBlockLinear
  EuclideanRectangularAdjoint EuclideanHomOperator HomSpaceTopology LinearGroupTopology.
From MK2 Require Import ReachGraphCharts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ReachGraphMetric.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation X := (R_n R (m+q)).
Local Notation P := (@euclidean_inner_product R m).
Local Notation Q := (@euclidean_inner_product R q).
Local Notation PX := (@euclidean_inner_product R (m+q)).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation ON := (@euclidean_operator_norm R m m).
Local Notation Diota := (@mk2_graph_differential R m q).
Local Notation adj := (@euclidean_rectangular_adjoint R m q).

Definition mk2_graph_metric (D : Hom V W) : Hom V V :=
  hom_of_linear (linear_id V)+hom_comp (adj D) D.

Lemma mk2_graph_metric_pairing (D : Hom V W) (u w : V) :
  P u (mk2_graph_metric D w) = PX (Diota D u) (Diota D w).
Proof.
by rewrite /mk2_graph_metric hom_addE hom_of_linearE hom_compE (bilDr (inner_bilinear hV))
  euclidean_rectangular_adjoint_pairing !mk2_graph_differentialE euclidean_block_join_inner.
Qed.

Lemma mk2_graph_metric_coercive (D : Hom V W) (u : V) :
  NV u^+2 <= P (mk2_graph_metric D u) u.
Proof.
rewrite (inner_symmetric hV) mk2_graph_metric_pairing !mk2_graph_differentialE
  euclidean_block_join_inner.
change (NV u^+2 <= P u u+Q (D u) (D u)).
rewrite -(@inner_norm_sqr R V P hV u) -(@inner_norm_sqr R W Q hW (D u)).
by rewrite lerDl exprn_ge0 ?inner_norm_nonnegative.
Qed.

Lemma mk2_graph_metric_norm_lower (D : Hom V W) (u : V) :
  NV u <= NV (mk2_graph_metric D u).
Proof.
case: (eqVneq u 0)=> [->|hu]; first by rewrite inner_norm0; exact: inner_norm_nonnegative.
have huP : 0 < NV u by rewrite inner_norm_gt0.
have h := le_trans (mk2_graph_metric_coercive D u)
  (inner_cauchy_upper hV (mk2_graph_metric D u) u).
by rewrite expr2 (ler_pM2r huP) in h.
Qed.

Lemma mk2_graph_metric_inverse (D : Hom V W) :
  exists I : Hom V V, cancel (mk2_graph_metric D) I /\
    cancel I (mk2_graph_metric D) /\ ON I <= 1.
Proof.
pose G := mk2_graph_metric D.
have hInj : injective G.
  move=> u v hUV; have h := mk2_graph_metric_norm_lower D (u-v).
  change (is_true (NV (u-v) <= NV (G (u-v)))) in h.
  rewrite (linB (hom_linear G) u v) hUV subrr inner_norm0 in h.
  have hEq : NV (u-v)=0 by apply/eqP; rewrite eq_le h inner_norm_nonnegative.
  by move/eqP: hEq; rewrite inner_norm_eq0 subr_eq0=> /eqP.
have [I [hIG hGI]] := @linear_group_inverse_exists R V P hV m (@coordinate_basis R m)
  (@coordinate_basisP R m) G hInj.
exists I; split=> //; split=> //.
apply: hom_operator_norm_least; first exact: ler01.
move=> y; rewrite mul1r.
have h := mk2_graph_metric_norm_lower D (I y).
by change (is_true (NV (I y) <= NV (G (I y)))) in h; rewrite hGI in h.
Qed.
End ReachGraphMetric.
