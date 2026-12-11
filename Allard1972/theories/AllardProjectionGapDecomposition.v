(** Allard (1972), 8.9(3). Decompose the difference of two
    orthogonal projectors into the two cross projections. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerProductUP InnerProductLaws HilbertFormCompactness
  EuclideanHomOperator FiniteCoordinates HomSpaceTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section AllardProjectionGapDecomposition.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation pf f := (Id-f).

Local Lemma allard_projection_operator_bound (f : H) (u : X) : N (f u)<=ON f*N u.
Proof.
exact: (@hom_operator_norm_bound R X X P P hP hP n (@coordinate_basis R n) (@coordinate_basisP R n) f u).
Qed.

Local Lemma allard_projection_operator_least (f : H) c :
  0<=c -> (forall u, N (f u)<=c*N u) -> ON f<=c.
Proof.
exact: (@hom_operator_norm_least R X X P P hP hP n (@coordinate_basis R n) (@coordinate_basisP R n) f c).
Qed.

Local Lemma allard_projector_complement_value (f : H) (v : X) : pf f v = v-f v.
Proof. by rewrite (linB (hom_eval_linear v)) hom_of_linearE. Qed.

Lemma allard_projector_pythagoras (f : H) :
  (forall v, f (f v)=f v) -> (forall v w, P (f v) w = P v (f w)) ->
  forall v, N (f v)^+2+N (pf f v)^+2=N v^+2.
Proof.
move=> hf hs v.
have hOrth : P (f v) (pf f v)=0.
  by rewrite allard_projector_complement_value (bilBr (inner_bilinear hP))
    (hs v v) (hs v (f v)) hf subrr.
have h := @inner_sum_square R X P hP (f v) (pf f v).
rewrite hOrth !addr0 in h.
have hv : f v+pf f v=v by rewrite allard_projector_complement_value addrC subrK.
by rewrite hv in h; rewrite !inner_norm_sqr.
Qed.

Lemma allard_projector_nonexpansion (f : H) :
  (forall v, f (f v)=f v) -> (forall v w, P (f v) w = P v (f w)) ->
  forall v, N (f v)<=N v /\ N (pf f v)<=N v.
Proof.
move=> hf hs v.
have hp := allard_projector_pythagoras hf hs v.
split.
- rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative // -hp lerDl sqr_ge0.
  by [].
- rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative // -hp lerDr sqr_ge0.
  by [].
Qed.

Lemma allard_projection_gap_maximum (s t : H) :
  (forall v, s (s v)=s v) -> (forall v w, P (s v) w = P v (s w)) ->
  (forall v, t (t v)=t v) -> (forall v w, P (t v) w = P v (t w)) ->
  ON (s-t) = Num.max (ON (hom_comp (pf t) s)) (ON (hom_comp t (pf s))).
Proof.
move=> hS hSS hT hTS.
pose A := hom_comp (pf t) s.
pose B := hom_comp t (pf s).
pose G := s-t.
pose c := Num.max (ON A) (ON B).
have hN0 (f : H) : 0<=ON f := hom_operator_norm_nonnegative hP hP (@coordinate_basisP R n) f.
have hc0 : 0<=c by rewrite /c le_max !hN0.
have hA' v : A v = pf t (G v).
  rewrite /A /G hom_compE (linB (hom_eval_linear v)) (linB (hom_linear (pf t))) !allard_projector_complement_value.
  by rewrite hT subrr subr0.
have hB' v : B v = t (-G v).
  rewrite /B /G hom_compE allard_projector_complement_value (linB (hom_eval_linear v)) opprB.
  by rewrite !(linB (hom_linear t)) hT.
have hA : ON A<=ON G.
  apply: allard_projection_operator_least; first exact: hN0.
  move=> v; rewrite hA'.
  exact: le_trans (allard_projector_nonexpansion hT hTS (G v)).2 (allard_projection_operator_bound G v).
have hB : ON B<=ON G.
  apply: allard_projection_operator_least; first exact: hN0.
  move=> v; rewrite hB'.
  have h := (allard_projector_nonexpansion hT hTS (-G v)).1.
  by rewrite inner_normN in h; exact: le_trans h (allard_projection_operator_bound G v).
have hLo : c<=ON G by rewrite /c ge_max hA hB.
have hUp : ON G<=c.
  apply: allard_projection_operator_least=> // v.
  have hDecomp : G v = A v-B v.
    rewrite /G /A /B (linB (hom_eval_linear v)) !hom_compE !allard_projector_complement_value.
    by rewrite (linB (hom_linear t)) opprB addrA (addrAC (s v)) addrK.
  have hOrth : P (A v) (B v)=0.
    rewrite /A /B !hom_compE allard_projector_complement_value.
    by rewrite (bilBl (inner_bilinear hP)) (hTS (s v)) hT subrr.
  have hA2 : A v = A (s v) by rewrite /A !hom_compE hS.
  have hB2 : B v = B (pf s v).
    rewrite /B !hom_compE !allard_projector_complement_value (linB (hom_linear s)) hS subrr subr0.
    by [].
  have hAb := allard_projection_operator_bound A (s v); rewrite -hA2 in hAb.
  have hBb := allard_projection_operator_bound B (pf s v); rewrite -hB2 in hBb.
  have hCa : ON A<=c by rewrite /c le_max lexx.
  have hCb : ON B<=c by rewrite /c le_max lexx orbT.
  have hAa := le_trans hAb (ler_wpM2r (inner_norm_nonnegative hP _) hCa).
  have hBa := le_trans hBb (ler_wpM2r (inner_norm_nonnegative hP _) hCb).
  rewrite -(@ler_pXn2r R 2%N isT (N (G v)) (c*N v)
    (inner_norm_nonnegative hP (G v)) (mulr_ge0 hc0 (inner_norm_nonnegative hP v))).
  have hSq : N (G v)^+2=N (A v)^+2+N (B v)^+2.
    rewrite !inner_norm_sqr hDecomp.
    have hOrthN : P (A v) (-B v) = 0.
      have he : -(B v) = (-1:R)*:B v by rewrite scaleN1r.
      change (P (A v) (-(B v)) = 0).
      rewrite he (bilZr (inner_bilinear hP)) hOrth.
      change ((-1:R)*0 = 0); exact: mulr0.
    have hBB : P (-B v) (-B v) = P (B v) (B v).
      have he := inner_norm_sqr hP (-B v).
      by rewrite inner_normN (inner_norm_sqr hP (B v)) in he; exact: esym he.
    have h := @inner_sum_square R X P hP (A v) (-B v).
    by rewrite hOrthN hBB !addr0 in h.
  have hSqLe (x y : R) (hx : 0<=x) (hy : 0<=y) : x<=y -> x^+2<=y^+2.
    by rewrite (@ler_pXn2r R 2%N isT x y hx hy).
  have h1 := hSqLe _ _ (inner_norm_nonnegative hP (A v))
    (mulr_ge0 hc0 (inner_norm_nonnegative hP (s v))) hAa.
  have h2 := hSqLe _ _ (inner_norm_nonnegative hP (B v))
    (mulr_ge0 hc0 (inner_norm_nonnegative hP (pf s v))) hBa.
  rewrite hSq; apply: le_trans (lerD h1 h2) _.
  by rewrite !exprMn -mulrDr (allard_projector_pythagoras hS hSS).
change (ON G = c).
apply/eqP; by rewrite eq_le hLo hUp.
Qed.
End AllardProjectionGapDecomposition.
