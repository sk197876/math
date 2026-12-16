(** Kolasiński (2017), Remark 4.2, p. 867.
    Compute the projection gap from the slope of a linear graph. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology OperatorNorm OperatorNormUP.
From Allard Require Import AllardOrthogonalProjectors AllardProjectionGapDecomposition
  AllardProjectionDifferenceNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GraphSlopeProjection.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation proj := (is_orthogonal_projector hP (@coordinate_basisP R n) m).

Definition kolasinski_2017_linear_graph (t eta : H) : set X :=
  [set z | exists w, t w = w /\ z = w+eta w].

Lemma kolasinski_2017_graph_components (t eta : H) (w : X) :
  t w = w -> t (eta w) = 0 ->
  t (w+eta w) = w /\ (Id-t) (w+eta w) = eta w.
Proof.
move=> hw he.
have h : t (w+eta w) = w by rewrite (linD (hom_linear t)) hw he addr0.
split=> //.
by rewrite (linB (hom_eval_linear _)) hom_of_linearE h [w+eta w]addrC addrK.
Qed.

Lemma kolasinski_2017_slope_fraction (x y : R) :
  0<=x -> 0<=y -> x<=y -> x^+2/(1+x^+2)<=y^+2/(1+y^+2).
Proof.
move=> hx hy hxy.
have hD (c : R) : 0<1+c^+2 by have hc := sqr_ge0 c; lra.
rewrite ler_pdivrMr ?hD //.
have he : (y^+2/(1+y^+2))*(1+x^+2) = (y^+2*(1+x^+2))/(1+y^+2) by ring.
rewrite he ler_pdivlMr ?hD //.
have hSq := lerXn2r 2%N hx hy hxy.
nra.
Qed.

Theorem kolasinski_2017_4_2_projection_gap (s t eta : H) :
  proj s -> proj t ->
  (forall v, eta (t v) = eta v) ->
  (forall v, t (eta v) = 0) ->
  (forall z, s z = z <-> kolasinski_2017_linear_graph t eta z) ->
  ON (s-t)^+2 = ON eta^+2/(1+ON eta^+2).
Proof.
move=> hs ht hEta hEtaT hGraph.
have [_ _ hGap _ _] := allard_8_9_3 hs ht.
pose L := ON eta.
pose B := hom_comp (Id-t) s.
pose Q := L^+2/(1+L^+2).
have hL0 : 0<=L := hom_operator_norm_nonnegative hP hP (@coordinate_basisP R n) eta.
have hB0 : 0<=ON B := hom_operator_norm_nonnegative hP hP (@coordinate_basisP R n) B.
have hDen : 0<1+L^+2 by have hSquare := sqr_ge0 L; lra.
have hQ0 : 0<=Q by rewrite /Q divr_ge0 ?sqr_ge0 ?ltW.
have hNorm (f : H) z : N (f z)<=ON f*N z :=
  @hom_operator_norm_bound R X X P P hP hP n (@coordinate_basis R n) (@coordinate_basisP R n) f z.
have hSS := orthogonal_projector_idempotent hs.
have hTS := orthogonal_projector_idempotent ht.
have hsN := @allard_projector_nonexpansion R n s hSS (orthogonal_projector_symmetric hs).
have htN := @allard_projector_nonexpansion R n t hTS (orthogonal_projector_symmetric ht).
have hSq (x y : R) (hx : 0<=x) (hy : 0<=y) : x<=y -> x^+2<=y^+2 :=
  lerXn2r 2%N hx hy.
have hPyth w (hw : t w = w) : N (w+eta w)^+2 = N w^+2+N (eta w)^+2.
  have [hT hP] := kolasinski_2017_graph_components hw (hEtaT w).
  have h := @allard_projector_pythagoras R n t hTS (orthogonal_projector_symmetric ht) (w+eta w).
  by rewrite hT hP in h.
have hProjected w (hw : t w = w) : B (w+eta w) = eta w.
  have hS : s (w+eta w) = w+eta w := (hGraph _).2 (ex_intro _ w (conj hw erefl)).
  rewrite /B hom_compE hS.
  exact: (kolasinski_2017_graph_components hw (hEtaT w)).2.
have hUpper : ON B<=Num.sqrt Q.
  apply: (@hom_operator_norm_least R X X P P hP hP n _ (@coordinate_basisP R n) B
    (Num.sqrt Q) (sqrtr_ge0 _))=> z.
  have [w [hw hz]] := (hGraph (s z)).1 (hSS z).
  have hE : B z = eta w.
    by rewrite /B hom_compE hz; exact: (kolasinski_2017_graph_components hw (hEtaT w)).2.
  have hSqE := hSq _ _ (inner_norm_nonnegative hP _) (mulr_ge0 hL0 (inner_norm_nonnegative hP w))
    (hNorm eta w).
  rewrite -/L exprMn in hSqE.
  have hBound : N (eta w)^+2<=Q*N (s z)^+2.
    rewrite hz (hPyth _ hw) /Q.
    have hC : (L^+2/(1+L^+2))*(N w^+2+N (eta w)^+2) =
        (L^+2*(N w^+2+N (eta w)^+2))/(1+L^+2) by ring.
    rewrite hC ler_pdivlMr //.
    nra.
  have hG : N (eta w)<=Num.sqrt Q*N (s z).
    rewrite -(@ler_pXn2r R 2%N isT (N (eta w)) (Num.sqrt Q*N (s z))
      (inner_norm_nonnegative hP _) (mulr_ge0 (sqrtr_ge0 _) (inner_norm_nonnegative hP _))).
    by rewrite exprMn sqr_sqrtr.
  rewrite hE.
  exact: le_trans hG (ler_wpM2l (sqrtr_ge0 Q) (hsN z).1).
rewrite hGap -/B -/Q.
apply/eqP; rewrite eq_le; apply/andP; split.
- have hU := hSq _ _ hB0 (sqrtr_ge0 Q) hUpper.
  by rewrite sqr_sqrtr in hU.
- case: (eqVneq L 0)=> [hL|hL].
  + by rewrite /Q hL expr0n // mul0r sqr_ge0.
  + have hLP : 0<L by rewrite lt_neqAle hL0 andbT eq_sym.
    have hAtt := @linear_operator_normP R X X P P hP hP n _ (@coordinate_basisP R n) (hom_as_linear eta).
    have [v [hv hAttain]] := operator_norm_attained hAtt.
    pose w := t v.
    have hw : t w = w := hTS v.
    have hWE : N (eta w) = L by rewrite /w hEta; exact: hAttain.
    have hW1 : N w = 1.
      apply/eqP; rewrite eq_le (le_trans (htN v).1 hv) /=.
      have hZ := hNorm eta w.
      change (is_true (N (eta w)<=L*N w)) in hZ.
      rewrite hWE in hZ.
      have hBmul : L*1<=L*N w by rewrite mulr1.
      by move: hBmul; rewrite ler_pM2l.
    have hZ := hNorm B (w+eta w).
    rewrite (hProjected _ hw) hWE in hZ.
    have hZ2 := hSq _ _ hL0 (mulr_ge0 hB0 (inner_norm_nonnegative hP _)) hZ.
    rewrite exprMn (hPyth _ hw) hW1 hWE expr1n in hZ2.
    by rewrite /Q ler_pdivrMr // mulrC.
Qed.
End GraphSlopeProjection.
