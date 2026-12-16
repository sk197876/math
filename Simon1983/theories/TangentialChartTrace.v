(** Simon (1983), Section 7, pp. 42–43. In a manifold chart,
    the tangential divergence of a tangent field consists of
    the ordinary coordinate divergence and the variation of
    the chart volume. The identity below isolates the trace
    computation used in the compact-support case of 7.1. *)
From mathcomp Require Import all_boot all_order all_algebra reals matrix.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section TangentialChartTrace.
Variables (R : realType) (m n : nat).
Variables (J H : 'M[R]_(n,m)) (K Y : 'M[R]_m).

(** Here J is the chart derivative, K the inverse Gram matrix,
    Y the derivative of the coordinate vector field, and H the
    derivative of the chart derivative in the field direction.
    The chain and product rules give J *m Y + H for the derivative
    of the pulled-back ambient field. *)
Lemma simon_7_1_tangential_chart_trace :
  K *m (J^T *m J) = 1%:M ->
  \tr (K *m (J^T *m (J *m Y + H))) = \tr Y + \tr (K *m (J^T *m H)).
Proof.
move=> inverse_gram.
rewrite !mulmxDr linearD /=.
have chart : K *m (J^T *m (J *m Y)) = Y.
  rewrite (mulmxA J^T J Y) (mulmxA K (J^T *m J) Y).
  by rewrite inverse_gram mul1mx.
by rewrite chart.
Qed.

(** The logarithmic volume derivative is half the trace of the
    inverse Gram matrix against the Gram differential. The two
    terms of the Gram differential have the same trace. *)
Lemma simon_7_1_gram_variation_trace :
  K^T = K ->
  \tr (K *m (H^T *m J + J^T *m H)) = 2 * \tr (K *m (J^T *m H)).
Proof.
move=> symmetric_K.
have same : \tr (K *m (H^T *m J)) = \tr (K *m (J^T *m H)).
  rewrite -[LHS]mxtrace_tr !trmx_mul trmxK symmetric_K.
  by rewrite (mxtrace_mulC (J^T *m H)).
rewrite mulmxDr linearD /= same.
by rewrite mulrDl !mul1r.
Qed.

End TangentialChartTrace.
