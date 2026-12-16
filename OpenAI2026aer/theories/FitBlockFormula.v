(** OpenAI (2026), Lemma 7.1. The horizontal block of an orthogonal projection *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring.
From OpenAI2026aer Require Import FitGramFormula FitSecantFormula.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FitBlockFormula.
Variables (K : comNzRingType) (m l : nat).
Local Notation slope := 'M[K]_(l,m).
Local Notation base := 'M[K]_m.
Local Notation gram A := (1%:M+A^T *m A).
Local Notation unit := (1%:M : base).


Variables (A : slope) (G : base).

(** Source for [aer_fit_block_normal]: blueprint ce:fit.
    Subtract the slope of the graph from each projected
    horizontal basis vector. *)
Definition aer_fit_block_normal (H : base) (B : slope) := B-A *m H.
Local Notation S := aer_fit_block_normal.

(** Source for [aer_fit_block_square]: blueprint ce:fit.
    This Gram matrix consists of the scalar products of
    the horizontal columns of the difference of the two
    projections. *)
Definition aer_fit_block_square (H : base) (B : slope) :=
  (H-G)^T *m (H-G)+(B-A *m G)^T *m (B-A *m G).
Local Notation D := aer_fit_block_square.

Hypothesis metric : gram A *m G = unit.

(** Source for [aer_fit_block_inverse]: blueprint ce:fit.
    The two terms in the inverse metric reconstruct the
    identity on the horizontal space. *)
Lemma aer_fit_block_inverse :
  G *m A^T *m A = unit-G /\ A^T *m A *m G = unit-G.
Proof.
have [_ left] := aer_fit_inverse_symmetric metric.
rewrite mulmxDr mulmx1 mulmxA in left.
have right := metric.
rewrite mulmxDl mul1mx in right.
split; first by rewrite -left addrAC subrr add0r.
by rewrite -right addrAC subrr add0r.
Qed.

(** Source for [aer_fit_block_quadratic]: blueprint ce:fit.
    The Gram matrix of the horizontal columns of either
    projection equals its horizontal block. *)
Lemma aer_fit_block_quadratic (H : base) (B : slope) :
  H^T = H -> H *m H+B^T *m B = H ->
  D H B = H+G-(H *m G+B^T *m (A *m G))-(G *m H+(A *m G)^T *m B).
Proof.
move=> hs proj.
have [gs _] := aer_fit_inverse_symmetric metric.
have [left _] := aer_fit_block_inverse.
have own : G *m G+(A *m G)^T *m (A *m G) = G.
  by rewrite trmx_mul gs !mulmxA left mulmxBl mul1mx
    addrC subrK.
have change n (X Y : 'M[K]_(n,m)) : (X-Y)^T = X^T-Y^T
  by apply/matrixP=> i k; rewrite !mxE.
rewrite /D !change gs hs !mulmxBl !mulmxBr.
apply/matrixP=> i k.
have one := congr1 (fun X : base => X i k) proj.
have two := congr1 (fun X : base => X i k) own.
rewrite !mxE /= in one two *.
by rewrite -[H i k]one -[G i k]two; ring.
Qed.

(** Source for [aer_fit_block_expansion]: blueprint ce:fit.
    The error in the formula linear in the normal columns
    is exactly the negative Gram matrix of the gap. *)
Theorem aer_fit_block_expansion (H : base) (B : slope) :
  H^T = H -> H *m H+B^T *m B = H ->
  H-G = -(G *m A^T *m S H B+(S H B)^T *m A *m G)-D H B.
Proof.
move=> hs proj.
have [gs _] := aer_fit_inverse_symmetric metric.
have [left right] := aer_fit_block_inverse.
have one : G *m A^T *m S H B = (A *m G)^T *m B-(H-G *m H).
  by rewrite /S mulmxBr trmx_mul gs mulmxA left mulmxBl mul1mx.
have two : (S H B)^T *m A *m G = B^T *m (A *m G)-(H-H *m G).
  have change (X Y : slope) : (X-Y)^T = X^T-Y^T
    by apply/matrixP=> i k; rewrite !mxE.
  by rewrite /S change trmx_mul hs !mulmxBl -!mulmxA [A^T *m _]mulmxA
    right mulmxBr mulmx1.
rewrite one two (aer_fit_block_quadratic hs proj).
by apply/matrixP=> i k; rewrite !mxE; ring.
Qed.
End FitBlockFormula.
