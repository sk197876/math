(** MK2, Corollary 3.17. The energy equation in graph
    coordinates is the orthogonality of the ambient acceleration
    to the differential of the graph inclusion. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP EuclideanBlockCoordinates EuclideanBlockLinear EuclideanBlockLinearMaps EuclideanRectangularAdjoint.
From MK2 Require Import ReachGraphCharts ReachGraphMetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ReachGraphEnergyIdentity.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation P := (@euclidean_inner_product R m).
Local Notation Q := (@euclidean_inner_product R q).
Local Notation PX := (@euclidean_inner_product R (m+q)).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation Diota := (@mk2_graph_differential R m q).
Local Notation G := (@mk2_graph_metric R m q).
Local Notation adj := (@euclidean_rectangular_adjoint R m q).
Local Notation e := (@euclidean_last_injection_map R m q).

Definition mk2_graph_metric_derivative (D H : Hom V W) : Hom V V :=
  hom_comp (adj H) D + hom_comp (adj D) H.

Lemma mk2_graph_metric_derivative_pairing (D H : Hom V W) (u w : V) :
  P u (mk2_graph_metric_derivative D H w) = Q (H u) (D w)+Q (D u) (H w).
Proof.
by rewrite /mk2_graph_metric_derivative hom_addE !hom_compE
  (bilDr (inner_bilinear hV)) !euclidean_rectangular_adjoint_pairing.
Qed.

Lemma mk2_graph_energy_equation_normal (D : Hom V W) (K : Hom V (Hom V W)) (v a : V) :
  (forall u w, K u w=K w u) ->
  (forall w, P w (G D a + mk2_graph_metric_derivative D (K v) v) =
    P v (mk2_graph_metric_derivative D (K w) v)/2) ->
  forall w, PX (Diota D a + e (K v v)) (Diota D w)=0.
Proof.
move=> hSym hEnergy w.
have hEq := hEnergy w.
rewrite (bilDr (inner_bilinear hV)) !mk2_graph_metric_derivative_pairing in hEq.
rewrite (inner_symmetric hW (K w v) (D v)) (hSym w v) in hEq.
have hHalf : (Q (D v) (K v w)+Q (D v) (K v w))/2 = Q (D v) (K v w).
  pose c := Q (D v) (K v w).
  change ((c+c)/2=c).
  have he : c+c=c*(2:R) by rewrite mulr_natr mulr2n.
  by rewrite he mulfK ?pnatr_eq0.
rewrite hHalf (inner_symmetric hW (K v w) (D v)) in hEq.
have hNormal : P w (G D a)+Q (D w) (K v v)=0 by lra.
rewrite (inner_symmetric hX) (bilDr (inner_bilinear hX)) -mk2_graph_metric_pairing.
rewrite mk2_graph_differentialE /euclidean_last_injection_map.
change (P w (G D a) + PX (@euclidean_block_join R m q (w,D w))
  (@euclidean_block_join R m q ((0:V),K v v))=0).
by rewrite euclidean_block_join_inner (bil0r (inner_bilinear hV)) add0r.
Qed.
End ReachGraphEnergyIdentity.
