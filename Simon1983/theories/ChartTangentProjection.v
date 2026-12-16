(** Simon (1983), Section 7, pp. 42–43. In a regular chart,
    the tangential divergence is the trace against the differential
    projected to the image of the chart differential. *)
From mathcomp Require Import all_boot all_order all_algebra reals matrix.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section ChartTangentProjection.
Variables (R : realType) (m n : nat) (J : 'M[R]_(n,m)).
Local Notation A := (J^T *m J).
Local Notation K := (invmx A).
Local Notation Q := ((J *m K) *m J^T).

Lemma simon_7_1_chart_projection_fixes_derivative :
  A \in unitmx -> Q *m J = J.
Proof. by move=> invertible; rewrite -!mulmxA mulVmx // mulmx1. Qed.

Lemma simon_7_1_chart_projection_symmetric : Q^T = Q.
Proof.
have symmetric_K : K^T = K by rewrite trmx_inv trmx_mul trmxK.
by rewrite !trmx_mul symmetric_K trmxK mulmxA.
Qed.

Theorem simon_7_1_chart_projection_formula (S : 'M[R]_n) :
  A \in unitmx -> S^T = S -> S *m J = J ->
  (exists B : 'M[R]_(m,n), S = J *m B) -> S = Q.
Proof.
move=> invertible symmetric_S fixes_J [B factors].
have first : S *m Q = Q by rewrite !mulmxA fixes_J.
have second : Q *m S = Q.
  by move: (congr1 (fun T : 'M[R]_n => T^T) first);
    rewrite trmx_mul simon_7_1_chart_projection_symmetric symmetric_S.
have fixes_image : Q *m S = S.
  rewrite {1}factors mulmxA (simon_7_1_chart_projection_fixes_derivative invertible).
  exact: esym factors.
by rewrite -fixes_image second.
Qed.

End ChartTangentProjection.
