(** MK2, Corollary 3.17. Bounds for the induced metric and
    its derivative on the convex comparison domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerProductUP HilbertFormCompactness RealNormUP
  EuclideanRectangularAdjoint EuclideanHomOperator HomSpaceTopology FiniteCoordinates
  NormDifferentialUP NormDifferentialConvexBound InnerConvex.
From MK2 Require Import ReachGraphMetric ReachGraphEnergyIdentity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphMetricBounds.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation H := (Hom V W).
Local Notation B := (Hom V V).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation PV := (@euclidean_inner_product R m).
Local Notation PW := (@euclidean_inner_product R q).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation NB := (@euclidean_operator_norm R m m).
Local Notation GB := (@euclidean_operator_norm_is_norm R m m).
Local Notation adj := (@euclidean_rectangular_adjoint R m q).
Local Notation G := (@mk2_graph_metric R m q).
Local Notation DG := (@mk2_graph_metric_derivative R m q).

Lemma mk2_rectangular_adjoint_bound (D : H) (M : R) (y : W) :
  0<=M -> (forall z, NW (D z)<=M*NV z) -> NV (adj D y)<=M*NW y.
Proof.
move=> hM hD.
pose z := adj D y.
change (NV z<=M*NW y).
case: (eqVneq z 0)=> [->|hz]; first by rewrite inner_norm0 mulr_ge0 ?inner_norm_nonnegative.
have hz0 : 0<NV z by rewrite inner_norm_gt0.
have hPair : PV z z=PW (D z) y by rewrite {2}/z euclidean_rectangular_adjoint_pairing.
have hBound := inner_cauchy_upper hW (D z) y.
have he : PV z z=NV z*NV z by rewrite -(@inner_norm_sqr R V PV hV z) expr2.
have hb := ler_wpM2r (inner_norm_nonnegative hW y) (hD z).
have h := le_trans hBound hb.
rewrite -hPair he [M*NV z]mulrC -mulrA (ler_pM2l hz0) in h.
exact h.
Qed.

Lemma mk2_graph_metric_uniform_bound (D : H) (gamma : R) :
  0<=gamma -> (forall z, NW (D z)<=gamma*NV z) -> NB (G D)<=1+gamma^+2.
Proof.
move=> hg hD.
apply: hom_operator_norm_least; first by rewrite addr_ge0 ?ler01 ?exprn_ge0.
move=> w; rewrite /mk2_graph_metric hom_addE hom_of_linearE hom_compE.
apply: le_trans (inner_norm_triangle hV _ _) _.
have h1 := @mk2_rectangular_adjoint_bound D gamma (D w) hg hD.
have h2 := ler_wpM2l hg (hD w).
have h := lerD (lexx (NV w)) (le_trans h1 h2).
rewrite [gamma*(gamma*NV w)]mulrA -expr2 in h.
by rewrite mulrDl mul1r.
Qed.

Lemma mk2_graph_metric_derivative_uniform_bound
    (D : H) (K : Hom V H) (gamma Delta : R) :
  0<=gamma -> 0<=Delta ->
  (forall z, NW (D z)<=gamma*NV z) ->
  (forall w z, NW (K w z)<=Delta*(NV w*NV z)) ->
  forall w, NB (DG D (K w)) <= (2*gamma*Delta)*NV w.
Proof.
move=> hg hDelta hD hK w.
pose k := Delta*NV w.
have hk : 0<=k by rewrite /k mulr_ge0 ?inner_norm_nonnegative.
have hKw z : NW (K w z)<=k*NV z by rewrite /k -mulrA.
apply: hom_operator_norm_least.
  by rewrite !mulr_ge0 ?ler0n ?inner_norm_nonnegative.
move=> v; rewrite /mk2_graph_metric_derivative hom_addE !hom_compE.
apply: le_trans (inner_norm_triangle hV _ _) _.
have h1 := @mk2_rectangular_adjoint_bound (K w) k (D v) hk hKw.
have h2 := @mk2_rectangular_adjoint_bound D gamma (K w v) hg hD.
have hSum := lerD (le_trans h1 (ler_wpM2l hk (hD v)))
  (le_trans h2 (ler_wpM2l hg (hKw v))).
apply: le_trans hSum _.
suff -> : k*(gamma*NV v)+gamma*(k*NV v)=((2*gamma*Delta)*NV w)*NV v by [].
by rewrite /k; ring.
Qed.

Lemma mk2_graph_metric_lipschitz_bound (A J : set V) (D : V->H)
    (K : V->Hom V H) (L : V->Hom V B) (gamma Delta : R) :
  is_inner_convex J -> 0<=gamma -> 0<=Delta ->
  (forall x, J x -> has_norm_differential NV NB A (fun y=>G (D y)) x (L x)) ->
  (forall x, J x -> forall w, L x w=DG (D x) (K x w)) ->
  (forall x, J x -> forall v, NW (D x v)<=gamma*NV v) ->
  (forall x, J x -> forall w v, NW (K x w v)<=Delta*(NV w*NV v)) ->
  forall x y, J x -> J y -> NB (G (D x)-G (D y)) <= (2*gamma*Delta)*NV (x-y).
Proof.
move=> hConvex hg hd hL hLE hD hK.
have h0 : 0<=2*gamma*Delta by rewrite !mulr_ge0 ?ler0n.
apply: (@norm_differential_convex_bound R V B NV NB GV GB A J
  (fun y=>G (D y)) (2*gamma*Delta) hConvex h0).
move=> z hz; exists (L z); split; first exact: hL.
move=> w; rewrite (hLE z hz w).
exact: (@mk2_graph_metric_derivative_uniform_bound (D z) (K z) gamma Delta
  hg hd (hD z hz) (hK z hz) w).
Qed.
End ReachGraphMetricBounds.
