(** Federer (1969), 4.1.32, p. 393: limits
    on common smooth tests preserve the original
    linear combinations. This scalar adapter uses
    the earlier finite order-limit error criterion
    and scalar-continuity law.  *)
From mathcomp Require Import all_boot all_order all_algebra reals
  constructive_ereal lra.
From Federer Require Import ExtendedRealOrderLimit RealErrorOrderLimit
  ExtendedIncreasingLimitSupremum RealScalarOrderLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [real_finite_order_limit_sum]: sums
    of the original finite real limits converge
    to the sum, supporting the halfspace restriction
    argument in 4.1.32, p. 393. *)
Theorem real_finite_order_limit_sum (R:realType) (u v:nat->R) (a b:R):
  extended_order_limit (fun k=>(u k)%:E) a%:E->
  extended_order_limit (fun k=>(v k)%:E) b%:E->
  extended_order_limit (fun k=>(u k+v k)%:E) (a+b)%:E.
Proof.
move=>hU hV;apply:real_error_extended_order_limit=>epsilon hEpsilon.
have hHalf:0<epsilon/2 by rewrite divr_gt0 // ltr0n.
have[N hN]:=@extended_finite_order_limit_error R u a (epsilon/2) hU hHalf.
have[M hM]:=@extended_finite_order_limit_error R v b (epsilon/2) hV hHalf.
exists (maxn N M)=>k hk.
have hFirst:=hN k (leq_trans (leq_maxl _ _) hk).
have hSecond:=hM k (leq_trans (leq_maxr _ _) hk).
have hDifference:u k+v k-(a+b)=(u k-a)+(v k-b).
  by rewrite opprD addrACA.
rewrite hDifference.
have hTriangle:=ler_normD (u k-a) (v k-b).
apply:le_lt_trans hTriangle _.
lra.
Qed.

(** Source for [real_finite_order_limit_linear]: the
    preceding sum and original scalar law give
    every real linear combination of finite limits,
    supporting 4.1.32, p. 393. *)
Theorem real_finite_order_limit_linear (R:realType) (u v:nat->R) (a b c:R):
  extended_order_limit (fun k=>(u k)%:E) a%:E->
  extended_order_limit (fun k=>(v k)%:E) b%:E->
  extended_order_limit (fun k=>(c*u k+v k)%:E) (c*a+b)%:E.
Proof.
move=>hU hV;apply:real_finite_order_limit_sum=>//.
exact:real_scalar_order_limit hU.
Qed.
