(** Simon (1983), Section 7, pp. 42–43. In an injective
    chart the projected trace of the tangent field is the
    sum of the coordinate divergence and the derivative of
    the logarithm of the area Jacobian along the field. *)
From mathcomp Require Import all_boot all_order all_algebra reals matrix.
From Simon1983 Require Import TangentialChartTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section ProjectedChartDivergence.
Variables (R : realType) (m n : nat).
Variables (J H : 'M[R]_(n,m)) (K Y : 'M[R]_m) (S D : 'M[R]_n).

Theorem simon_7_1_projected_chart_divergence :
  S = J *m K *m J^T -> K *m (J^T *m J) = 1%:M -> D *m J = J *m Y + H ->
  \tr (D *m S) = \tr Y + \tr (K *m (J^T *m H)).
Proof.
move=> projection inverse_gram derivative.
rewrite projection -!(mulmxA J) (mulmxA D) (mxtrace_mulC (D *m J)) -mulmxA derivative.
exact: simon_7_1_tangential_chart_trace inverse_gram.
Qed.

End ProjectedChartDivergence.
