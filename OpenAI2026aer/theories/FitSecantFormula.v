(** OpenAI (2026), Lemma 7.1. The equation of the difference of two graphs *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring.
From OpenAI2026aer Require Import FitGramFormula.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FitSecantFormula.
Variables (K : comNzRingType) (m l : nat).
Local Notation slope := 'M[K]_(l,m).
Local Notation base := 'M[K]_m.
Local Notation gram A := (1%:M+A^T *m A).
Local Notation unit := (1%:M : base).


(** Source for [aer_fit_drift]: blueprint ce:fit.
    This is the matrix of coefficients of the first derivatives
    in one of the equations for the difference. *)
Definition aer_fit_drift (A B : slope) (G H F : base) :=
  let D := H *m F *m G in A *m D^T+B *m D.
Local Notation drift := aer_fit_drift.

(** Source for [aer_fit_equation_difference]: blueprint ce:fit.
    Use the mean curvature equation in horizontal coordinates.
    If the two graphs are minimal, the right side is a
    homogeneous elliptic system applied to their difference. *)
Theorem aer_fit_equation_difference (A B : slope) (G H D F : base) :
  gram A *m G = unit -> gram B *m H = unit ->
  \tr (G *m D)-\tr (H *m F) =
    \tr (G *m (D-F))-\tr ((drift A B G H F)^T *m (A-B)).
Proof.
move=> ga hb.
have same : G *m D-H *m F = G *m (D-F)+(G-H) *m F.
  by rewrite mulmxBr mulmxBl addrA subrK.
rewrite -raddfB same (aer_fit_inverse_increment ga hb) mulNmx
  raddfD raddfN.
exact (congr1 (fun z => \tr (G *m (D-F))-z)
  (aer_fit_trace_coefficient A B (A-B) G H F)).
Qed.

(** Source for [aer_fit_drift_increment]: blueprint ce:fit.
    Subtract the coefficient of the linearised equation
    at the second graph. Each term contains a difference
    of slopes or of inverse metrics. *)
Theorem aer_fit_drift_increment (A B : slope) (G H F : base) :
  let D := H *m F *m G in
  let E := H *m F *m (G-H) in
  drift A B G H F-drift B B H H F =
    (A-B) *m D^T+(B *m E^T+B *m E).
Proof.
move=> D E.
have diff (X Y : base) : (X-Y)^T = X^T-Y^T
  by apply/matrixP=> i j; rewrite !mxE.
rewrite /D /E /drift mulmxBl mulmxBr diff !mulmxBr.
have rule (a b c d e : slope) :
    a+b-(c+d) = a-e+(e-c+(b-d)).
  have drop : a-e+(e-c) = a-c by rewrite addrA subrK.
  by rewrite [RHS]addrA drop opprD [LHS]addrACA.
exact (rule _ _ _ _ _).
Qed.
End FitSecantFormula.
