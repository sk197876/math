(** OpenAI (2026), Lemma 7.1. The inverse metric in the equation of a minimal graph *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FitGramFormula.
Variables (K : comNzRingType) (m l : nat).
Local Notation slope := 'M[K]_(l,m).
Local Notation base := 'M[K]_m.
Local Notation gram A := (1%:M+A^T *m A).
Local Notation unit := (1%:M : base).


(** Source for [aer_fit_gram_symmetric]: blueprint ce:fit.
    The metric of the graph is symmetric. *)
Lemma aer_fit_gram_symmetric (A : slope) : (gram A)^T = gram A.
Proof.
have plus (X Y : base) : (X+Y)^T = X^T+Y^T
  by apply/matrixP=> i j; rewrite !mxE.
by rewrite plus trmx1 trmx_mul trmxK.
Qed.

(** Source for [aer_fit_inverse_symmetric]: blueprint ce:fit.
    A one-sided inverse of the metric is symmetric and is
    also a left inverse. *)
Lemma aer_fit_inverse_symmetric (A : slope) (G : base) :
  gram A *m G = unit -> G^T = G /\ G *m gram A = unit.
Proof.
move=> right.
have left : G^T *m gram A = unit.
  by rewrite -[gram A]aer_fit_gram_symmetric -trmx_mul right trmx1.
have same : G^T = G.
  by rewrite -[G^T]mulmx1 -right mulmxA left mul1mx.
by rewrite same in left; split.
Qed.

(** Source for [aer_fit_metric_increment]: blueprint ce:fit.
    Use the two end slopes in the two terms of the difference
    of the metric. *)
Lemma aer_fit_metric_increment (A B : slope) :
  gram A-gram B = A^T *m (A-B)+(A-B)^T *m B.
Proof.
have diff : (A-B)^T = A^T-B^T by apply/matrixP=> i j; rewrite !mxE.
by rewrite diff mulmxBr mulmxBl [RHS]addrA subrK opprD addrACA subrr add0r.
Qed.

(** Source for [aer_fit_inverse_increment]: blueprint ce:fit.
    The resolvent identity is exact, with the two inverses
    on the corresponding sides. *)
Theorem aer_fit_inverse_increment (A B : slope) (G H : base) :
  gram A *m G = unit -> gram B *m H = unit ->
  G-H = -(G *m (A^T *m (A-B)+(A-B)^T *m B) *m H).
Proof.
move=> ga hb.
have [_ ag] := aer_fit_inverse_symmetric ga.
by rewrite -aer_fit_metric_increment mulmxBr mulmxBl ag mul1mx
  -mulmxA hb mulmx1 opprB.
Qed.

(** Source for [aer_fit_trace_coefficient]: blueprint ce:fit.
    Move the two inverse factors and the Hessian to the
    coefficient of a first derivative. *)
Theorem aer_fit_trace_coefficient (A B E : slope) (G H F : base) :
  let D := H *m F *m G in
  \tr (G *m (A^T *m E+E^T *m B) *m H *m F) =
    \tr ((A *m D^T+B *m D)^T *m E).
Proof.
move=> D.
have plus (X Y : slope) : (X+Y)^T = X^T+Y^T
  by apply/matrixP=> i j; rewrite !mxE.
have cyclic (X : base) :
    \tr (G *m X *m H *m F) = \tr (D *m X).
  by rewrite -mulmxA mxtrace_mulC !mulmxA.
rewrite cyclic mulmxDr mxtraceD plus mulmxDl mxtraceD.
congr (_+_).
- by rewrite trmx_mul trmxK mulmxA.
by rewrite -[RHS]mxtrace_tr trmx_mul trmxK [LHS]mxtrace_mulC !mulmxA.
Qed.
End FitGramFormula.
