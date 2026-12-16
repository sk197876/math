(** MK2, Lemma 4.7. The Hilbert product of two endomorphisms
    is bounded by the dimension times their operator norms. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities FiniteCoordinates EuclideanHomOperator
  HomInner HomSpaceTopology HomOperatorNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Lemma mk2_height_trace_operator_bound (R : realType) (n : nat)
    (f g : Hom (R_n R n) (R_n R n)) :
  let hP := @euclidean_inner_productP R n in
  let bP := @coordinate_basisP R n in
  let ON := @euclidean_operator_norm R n n in
  `|hom_inner hP hP bP f g| <= n%:R*ON f*ON g.
Proof.
pose hP := @euclidean_inner_productP R n.
pose bP := @coordinate_basisP R n.
pose ON := @euclidean_operator_norm R n n.
change (is_true (`|hom_inner hP hP bP f g| <= n%:R*ON f*ON g)).
pose hH := hom_inner_productP hP hP bP.
pose N := inner_norm hH.
have hf : N f <= Num.sqrt (n%:R : R)*ON f := (hom_operator_norm_comparison hP hP bP f).2.
have hg : N g <= Num.sqrt (n%:R : R)*ON g := (hom_operator_norm_comparison hP hP bP g).2.
apply: le_trans (inner_cauchy hH f g) _.
have hf0 : 0<=ON f := hom_operator_norm_nonnegative hP hP bP f.
have hs0 : 0<=Num.sqrt (n%:R : R) := sqrtr_ge0 _.
have h := le_trans (ler_wpM2r (inner_norm_nonnegative hH g) hf)
  (ler_wpM2l (mulr_ge0 hs0 hf0) hg).
apply: le_trans h _.
have e : (Num.sqrt (n%:R : R))^+2=n%:R := sqr_sqrtr (ler0n R n).
have he : (Num.sqrt (n%:R : R)*ON f)*(Num.sqrt (n%:R : R)*ON g) = n%:R*ON f*ON g.
  rewrite mulrACA -expr2 e.
  by rewrite mulrA.
by rewrite he.
Qed.
