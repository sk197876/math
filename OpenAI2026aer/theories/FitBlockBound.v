(** OpenAI (2026), Lemma 7.1. Bounds for the normal row and its quadratic remainder *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitBlockFormula FitBlockTrace FitDriftFormula.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope ring_scope.

Section FitBlockBound.
Variables (R : realType) (m l : nat).
Local Notation C := (ComplexScalars.C R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation slope := 'M[C]_(l,m).
Local Notation base := 'M[C]_m.
Local Notation gram A := (1%:M+A^T *m A).
Local Notation unit := (1%:M : base).

Variables (A : slope) (G H F : base) (B : slope).
Local Notation S := (@aer_fit_block_normal C m l A H B).
Local Notation D := (@aer_fit_block_square C m l A G H B).
Local Notation Z := (@aer_fit_flux_drift C m l A G F).
Variables (e L : R).
Hypotheses (ep : 0 <= e) (lp : 0 <= L)
  (baseGap : forall i j, N (H i j-G i j) <= e)
  (vertGap : forall r j, N (B r j-(A *m G) r j) <= e).
Local Notation M := (m%:R : R).
Local Notation T := ((m+l)%:R : R).


(** Source for [aer_fit_gram_bound]: blueprint eq:ce:moment.
    A Gram matrix entry is the sum of products of two
    coefficients of the projection gap. *)
Lemma aer_fit_gram_bound p (U : 'M[C]_(p,m)) i j :
  (forall r k, N (U r k) <= e) ->
  N ((U^T *m U) i j) <= p%:R*(e*e).
Proof.
move=> bd; rewrite mxE.
have cap : (\sum_(r<p) N (U^T i r*U r j)) <= \sum_(r<p) (e*e).
  apply: ler_sum=> r _.
  rewrite mxE complex_modulus_mul.
  exact (ler_pM (complex_modulus_ge0 _) (complex_modulus_ge0 _) (bd _ _) (bd _ _)).
rewrite sumr_const card_ord -mulr_natl in cap.
exact (le_trans (real_seminorm_sum gn.1 _) cap).
Qed.

(** Source for [aer_fit_square_bound]: blueprint eq:ce:moment.
    Add the horizontal and vertical Gram bounds. *)
Lemma aer_fit_square_bound i j : N (D i j) <= T*(e*e).
Proof.
rewrite /D mxE natrD mulrDl.
apply: le_trans (real_seminorm_triangle gn.1 _ _) _.
apply: lerD; apply: aer_fit_gram_bound=> r k; rewrite mxE mxE.
- exact (baseGap _ _).
exact (vertGap _ _).
Qed.

(** Source for [aer_fit_normal_bound]: blueprint eq:ce:moment.
    Subtract the horizontal correction using the same slope
    as the graph tangent plane. *)
Lemma aer_fit_normal_bound r i :
  (forall t j, N (A t j) <= L) -> N (S r i) <= e+M*(L*e).
Proof.
move=> slope0.
have eqn : S = B-A *m G-A *m (H-G)
  by rewrite /S mulmxBr opprB addrA subrK.
have entry (X Y : slope) : (X-Y) r i = X r i-Y r i by rewrite mxE mxE.
rewrite eqn !entry.
apply: le_trans (real_seminorm_triangle gn.1 _ _) _.
rewrite (real_seminorm_negate gn.1) [(A *m (H-G)) r i]mxE.
apply: lerD (vertGap _ _) _.
have cap : (\sum_(j<m) N (A r j*(H-G) j i)) <= \sum_(j<m) (L*e).
  apply: ler_sum=> j _.
  rewrite mxE mxE complex_modulus_mul.
  exact (ler_pM (complex_modulus_ge0 _) (complex_modulus_ge0 _) (slope0 _ _) (baseGap _ _)).
rewrite sumr_const card_ord -mulr_natl in cap.
exact (le_trans (real_seminorm_sum gn.1 _) cap).
Qed.

(** Source for [aer_fit_block_defect_bound]: blueprint eq:ce:moment.
    The second derivative enters linearly. The error is quadratic
    in the gap between the two tangent projections. *)
Theorem aer_fit_block_defect_bound :
  gram A *m G = unit -> H^T = H -> H *m H+B^T *m B = H ->
  F^T = F -> \tr (G *m F) = 0 ->
  (forall i j, N (F i j) <= L) ->
  N ((\sum_(h<l) \sum_(i<m) Z h i*S h i) -
    (\sum_(i<m) \sum_(j<m) F i j*H i j)) <= M*(M*(L*(T*(e*e)))).
Proof.
move=> metric hs proj fs minimal bd.
rewrite (aer_fit_block_trace_sum metric hs proj fs minimal).
have times (v0 : R) : (\sum_(d<m) v0) = m%:R*v0
  by rewrite sumr_const card_ord mulr_natl.
have row i : N (\sum_(j<m) F i j*D j i) <= M*(L*(T*(e*e))).
  have cap : (\sum_(j<m) N (F i j*D j i)) <= \sum_(j<m) (L*(T*(e*e))).
    apply: ler_sum=> j _; rewrite complex_modulus_mul.
    exact (ler_pM (complex_modulus_ge0 _) (complex_modulus_ge0 _)
      (bd _ _) (aer_fit_square_bound _ _)).
  rewrite times in cap.
  exact (le_trans (real_seminorm_sum gn.1 _) cap).
have cap : (\sum_(i<m) N (\sum_(j<m) F i j*D j i)) <= \sum_(i<m) (M*(L*(T*(e*e))))
  by apply: ler_sum=> i _; exact (row i).
rewrite times in cap.
exact (le_trans (real_seminorm_sum gn.1 _) cap).
Qed.
End FitBlockBound.
