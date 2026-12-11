(** Giusti (2003), section 10.2, equation (10.32), and
    section 10.4, equation (10.61). The constant coefficient
    array defines a bounded symmetric bilinear form on the
    finite product of the scalar quadratic spaces. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals ring.
From Federer Require Import Bilinear InnerProductUP InnerNorm InnerNormInequalities NormBoundedBilinearUP.
From Giusti2003 Require Import FiniteHilbertProduct.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section DirichletCoordinateBilinearForm.
Variables (R : realType) (V : lmodType R) (I : finType).
Variable dot : V -> V -> R.
Hypothesis hDot : is_inner_product dot.
Local Notation W := [the lmodType R of {ffun I -> V}].
Local Notation N := (inner_norm hDot).
Local Notation hW := (@giusti_product_inner_product R V I dot hDot).
Local Notation NW := (inner_norm hW).
Local Notation NS := (fun z : R^o => `|z|).
Variable coeff : I -> I -> R.

Definition giusti_10_32_coordinate_bilinear_form (u v : W) : R :=
  \sum_i \sum_j coeff i j*dot (u i) (v j).

Local Notation A := giusti_10_32_coordinate_bilinear_form.

Lemma giusti_10_32_coordinate_form_symmetric :
  (forall i j, coeff i j=coeff j i) -> is_symmetric_bilinear A.
Proof.
move=> hC; split; last first.
  move=> u v; rewrite /A [in RHS]exchange_big.
  apply: eq_bigr=> i _; apply: eq_bigr=> j _.
  by rewrite (hC i j) (inner_symmetric hDot (u i) (v j)).
split.
- move=> v a u w.
  change (A (a*:u+w) v=a*A u v+A w v).
  rewrite /A mulr_sumr -big_split.
  apply: eq_bigr=> i _; rewrite mulr_sumr -big_split.
  apply: eq_bigr=> j _; rewrite !ffunE (inner_bilinear hDot).1.
  change (coeff i j * (a*dot (u i) (v j)+dot (w i) (v j)) =
    a*(coeff i j*dot (u i) (v j))+coeff i j*dot (w i) (v j)).
  ring.
move=> u a v w.
change (A u (a*:v+w)=a*A u v+A u w).
rewrite /A mulr_sumr -big_split.
apply: eq_bigr=> i _; rewrite mulr_sumr -big_split.
apply: eq_bigr=> j _; rewrite !ffunE (inner_bilinear hDot).2.
change (coeff i j * (a*dot (u i) (v j)+dot (u i) (w j)) =
  a*(coeff i j*dot (u i) (v j))+coeff i j*dot (u i) (w j)).
ring.
Qed.

Definition giusti_10_32_coordinate_form_bound : R := \sum_i \sum_j `|coeff i j|.

Theorem giusti_10_32_coordinate_form_boundE :
  let C := giusti_10_32_coordinate_form_bound in
  0 <= C /\ forall u v : W, `|A u v| <= C*(NW u)*(NW v).
Proof.
move=> C; split.
- by apply: sumr_ge0=> i _; apply: sumr_ge0=> j _; exact: normr_ge0.
move=> u v.
have hPos := inner_norm_nonnegative hW u.
have hPos0 := inner_norm_nonnegative hW v.
have hUp (i j : I) : `|dot (u i) (v j)| <= NW u*NW v.
  apply: le_trans (inner_cauchy hDot _ _) _.
  exact: ler_pM (inner_norm_nonnegative hDot _) (inner_norm_nonnegative hDot _)
    (@giusti_product_coordinate_norm R V I dot hDot u i)
    (@giusti_product_coordinate_norm R V I dot hDot v j).
rewrite -mulrA /C /giusti_10_32_coordinate_form_bound mulr_suml.
apply: le_trans (ler_norm_sum _ _ _) _.
apply: ler_sum=> i _; rewrite mulr_suml.
apply: le_trans (ler_norm_sum _ _ _) _.
apply: ler_sum=> j _; rewrite normrM.
exact: (@ler_wpM2l R _ (normr_ge0 _) _ _ (hUp i j)).
Qed.
End DirichletCoordinateBilinearForm.
