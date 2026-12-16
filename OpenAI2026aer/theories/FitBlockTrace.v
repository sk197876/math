(** OpenAI (2026), Lemma 7.1. The quadratic error in the normal displacement equation *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring.
From OpenAI2026aer Require Import FitBlockFormula FitDriftFormula FitGramFormula.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FitBlockTrace.
Variables (K : comNzRingType) (m l : nat).
Local Notation slope := 'M[K]_(l,m).
Local Notation base := 'M[K]_m.
Local Notation gram A := (1%:M+A^T *m A).
Local Notation unit := (1%:M : base).

Variables (A : slope) (G H F : base) (B : slope).
Local Notation S := (@aer_fit_block_normal K m l A H B).
Local Notation D := (@aer_fit_block_square K m l A G H B).
Local Notation Z := (@aer_fit_flux_drift K m l A G F).
Hypotheses (metric : gram A *m G = unit) (hs : H^T = H)
  (proj : H *m H+B^T *m B = H) (fs : F^T = F).


(** Source for [aer_fit_block_trace]: blueprint eq:ce:moment.
    The displacement equation has a quadratic error before
    projection. The mean term vanishes for a minimal graph. *)
Lemma aer_fit_block_trace :
  \tr (Z^T *m S)-\tr (F *m H) = \tr (F *m D)-\tr (G *m F).
Proof.
have [sym _] := aer_fit_inverse_symmetric metric.
have expand := aer_fit_block_expansion metric hs proj.
have same := congr1 (fun X : base => \tr (F *m X)) expand.
rewrite [F *m (H-G)]mulmxBr [F *m (_-D)]mulmxBr in same.
have trB (X Y : base) : \tr (X-Y) = \tr X-\tr Y by rewrite raddfB.
rewrite trB trB in same.
rewrite (@aer_fit_flux_drift_pair K m l A S G F sym fs) in same.
rewrite [\tr (F *m G)]mxtrace_mulC in same.
have key : \tr (F *m H) = \tr (Z^T *m S)-\tr (F *m D)+\tr (G *m F)
  by rewrite -same subrK.
by rewrite key; ring.
Qed.

(** Source for [aer_fit_block_trace_sum]: blueprint eq:ce:moment.
    The coordinate formula agrees with the contractions that
    define the projected distributions. *)
Theorem aer_fit_block_trace_sum :
  \tr (G *m F) = 0 ->
  (\sum_(h<l) \sum_(i<m) Z h i*S h i) -
  (\sum_(i<m) \sum_(j<m) F i j*H i j) =
  \sum_(i<m) \sum_(j<m) F i j*D j i.
Proof.
move=> minimal.
have pair : (\sum_(h<l) \sum_(i<m) Z h i*S h i) = \tr (Z^T *m S).
  rewrite /mxtrace exchange_big; apply: eq_bigr=> i _.
  rewrite [RHS]mxE; by apply: eq_bigr=> h _; rewrite [Z^T i h]mxE.
have trace : (\sum_(i<m) \sum_(j<m) F i j*H i j) = \tr (F *m H).
  rewrite /mxtrace; apply: eq_bigr=> i _.
  rewrite [RHS]mxE; apply: eq_bigr=> j _.
  by rewrite -{1}hs [H^T i j]mxE.
rewrite pair trace aer_fit_block_trace minimal subr0 /mxtrace.
by apply: eq_bigr=> i _; rewrite [LHS]mxE.
Qed.
End FitBlockTrace.
