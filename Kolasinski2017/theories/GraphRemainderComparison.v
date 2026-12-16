(** Kolasiński (2017), Corollary 4.3, p. 867.
    Compare the graph remainder with its component normal to the tangent. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology.
From Allard Require Import AllardOrthogonalProjectors AllardProjectionGapDecomposition.
From Kolasinski2017 Require Import GraphSlopeProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GraphRemainderComparison.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation proj := (is_orthogonal_projector hP (@coordinate_basisP R n) m).

Lemma kolasinski_2017_projection_gap_root (s t eta : H) :
  ON (s-t)^+2 = ON eta^+2/(1+ON eta^+2) ->
  ON (s-t) = ON eta/Num.sqrt (1+ON eta^+2).
Proof.
move=> hQ.
pose L := ON eta.
pose W := Num.sqrt (1+L^+2).
have hL := hom_operator_norm_nonnegative hP hP (@coordinate_basisP R n) eta.
have hB := hom_operator_norm_nonnegative hP hP (@coordinate_basisP R n) (s-t).
have hD : 0<=1+L^+2 by rewrite addr_ge0 ?sqr_ge0 ?ler01.
have hW : 0<=W := sqrtr_ge0 _.
have hQ0 : 0<=L/W by rewrite divr_ge0.
have hSq : (L/W)^+2 = L^+2/(1+L^+2).
  by rewrite exprMn exprVn /W sqr_sqrtr.
have he : ON (s-t)^+2 = (L/W)^+2 by rewrite hSq hQ.
apply/eqP; rewrite eq_le
  -(@ler_pXn2r R 2%N isT (ON (s-t)) (L/W) hB hQ0)
  -(@ler_pXn2r R 2%N isT (L/W) (ON (s-t)) hQ0 hB).
by rewrite he lexx.
Qed.

Lemma kolasinski_2017_slope_root_lt1 (L : R) :
  0<=L -> L/Num.sqrt (1+L^+2)<1.
Proof.
move=> hL.
have hD : 0<1+L^+2 by have hS := sqr_ge0 L; lra.
pose w := Num.sqrt (1+L^+2).
have hw : 0<w by rewrite /w sqrtr_gt0.
rewrite ltr_pdivrMr // mul1r.
rewrite -(@ltr_pXn2r R 2%N isT L w hL (ltW hw)) /w sqr_sqrtr ?ltW //.
by rewrite [1+L^+2]addrC ltrDl.
Qed.

Theorem kolasinski_2017_4_3_remainder_comparison (s t eta : H) (c u : X) :
  proj s -> proj t ->
  (forall v, eta (t v) = eta v) ->
  (forall v, t (eta v) = 0) ->
  (forall z, s z = z <-> kolasinski_2017_linear_graph t eta z) ->
  t u = 0 -> s (c-u) = c-u ->
  let v := (Id-s) c in
  N v <= N u /\ N u <= (1-ON eta/Num.sqrt (1+ON eta^+2))^-1*N v.
Proof.
move=> hs ht he heT hG hu hc v.
have hAngle := kolasinski_2017_4_2_projection_gap hs ht he heT hG.
have hRoot := kolasinski_2017_projection_gap_root hAngle.
pose k := ON (s-t).
have hK0 : 0<=k := hom_operator_norm_nonnegative hP hP (@coordinate_basisP R n) (s-t).
have hK1 : k<1.
  rewrite /k hRoot; apply: kolasinski_2017_slope_root_lt1.
  exact: hom_operator_norm_nonnegative.
have hV : v = (Id-s) u.
  apply/eqP.
  by rewrite /v -subr_eq0 -(linB (hom_linear (Id-s)))
    (linB (hom_eval_linear _)) hom_of_linearE hc subrr.
have hU : u-v = s u.
  by rewrite hV (linB (hom_eval_linear _)) hom_of_linearE opprB addrCA subrr addr0.
have hN := @allard_projector_nonexpansion R n s (orthogonal_projector_idempotent hs)
  (orthogonal_projector_symmetric hs) u.
split; first by rewrite hV; exact: hN.2.
have h0 := @hom_operator_norm_bound R X X P P hP hP n (@coordinate_basis R n)
  (@coordinate_basisP R n) (s-t) u.
rewrite (linB (hom_eval_linear _)) hu subr0 -/k in h0.
have hTri := inner_norm_triangle hP (u-v) v.
rewrite subrK hU in hTri.
have hLow : (1-k)*N u<=N v.
  rewrite mulrBl mul1r lerBlDr addrC.
  exact: le_trans hTri (lerD h0 (lexx _)).
have hk : 0<1-k by rewrite subr_gt0.
by rewrite -hRoot -/k [(1-k)^-1*N v]mulrC ler_pdivlMr // [N u*(1-k)]mulrC.
Qed.
End GraphRemainderComparison.
