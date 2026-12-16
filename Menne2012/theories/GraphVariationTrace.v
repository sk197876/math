(** Menne (2012), 2.6, p. 13. On a single graph sheet the
    tangential trace of a vertical variation is the trace
    in base coordinates with the inverse graph Gram matrix. *)
From mathcomp Require Import all_boot all_order all_algebra
  reals matrix.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section GraphVariationTrace.
Variables (R : realType) (m l n : nat).
Variables (p : 'M[R]_(m,n)) (q : 'M[R]_(l,n)).
Variables (L H : 'M[R]_(l,m)) (K : 'M[R]_m).
Local Notation J := (p^T+q^T*m L).
Local Notation P := (J*m K*m J^T).
Local Notation C := (q^T*m H*m p).

Theorem menne2012_2_6_graph_vertical_trace :
  p*m p^T = 1%:M -> q*m q^T = 1%:M -> p*m q^T = 0 ->
  \tr (C*m P) = \tr (K*m (L^T*m H)).
Proof.
move=> pp qq pq.
have qp : q*m p^T = 0.
  have h := congr1 (fun M : 'M[R]_(m,l) => M^T) pq.
  by rewrite trmx_mul trmxK trmx0 in h.
have pJ : p*m J = 1%:M by rewrite mulmxDr pp mulmxA pq mul0mx addr0.
have qJ : q*m J = L by rewrite mulmxDr qp mulmxA qq mul1mx add0r.
have Jq : J^T*m q^T = L^T.
  by move: (congr1 (fun M : 'M[R]_(l,m) => M^T) qJ); rewrite trmx_mul.
have compose : C*m P = q^T*m (H*m K*m J^T).
  by rewrite -!mulmxA [p*m (J*m _)]mulmxA pJ mul1mx !mulmxA.
rewrite compose (mxtrace_mulC q^T) -!mulmxA Jq.
by rewrite (mxtrace_mulC H) -(mulmxA K L^T H).
Qed.

End GraphVariationTrace.
