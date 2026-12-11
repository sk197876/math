(** Giusti (2003), Theorem 3.9(ii), p. 94. The supremum estimate
    for the differences gives uniform convergence on the common
    compact carrier. Its limit satisfies the same Hölder bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import ExtendedIncreasingLimitSupremum RealNormUP NormMetric NormClassOneUP NormUniformLimitClassZero
  FlatChainsModNuRealLimits RealErrorOrderLimit RealSequenceLimitArithmetic RealScalarOrderLimits
  ExtendedRealOrderLimit ExtendedRealLimitBounds.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevMorreyUniformLimit.
Variables (R : realType) (X : lmodType R) (NX : X -> R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Variables (f : nat -> X -> R^o) (K : set X) (A : R).
Variable r : X -> X -> R.
Local Notation Uniform f0 u := (forall eps : R, 0 < eps -> exists j : nat,
  forall n, (j <= n)%N -> forall x, `|f0 n x-u x| < eps).
Local Notation Lim z b := (extended_order_limit (fun j => (z j)%:E) b%:E).

Lemma giusti_3_9_real_limit_inequality (a b : nat -> R) (c d : R) :
  Lim a c -> Lim b d -> (forall j, a j <= b j) -> c <= d.
Proof.
move=> ha hb h.
have hDiff := @real_sequence_limit_subtract R b a d c hb ha.
have hL := @extended_order_limit_lower_bound R (fun j => (b j-a j)%:E) (d-c)%:E 0%E hDiff.
have h0 : (0 <= (d-c)%:E)%E by apply: hL=> j; rewrite lee_fin subr_ge0.
by move: h0; rewrite lee_fin subr_ge0.
Qed.

Theorem giusti_3_9_uniform_holder_limit (b : nat -> R) (C : R) :
  (forall j, norm_class_zero NX NS setT (f j)) ->
  (forall j x, ~ K x -> f j x=0) ->
  (forall eps : R, 0 < eps -> exists j : nat, forall n k,
    (j <= n)%N -> (j <= k)%N -> forall x, `|f n x-f k x| < eps) ->
  Lim b A ->
  (forall j x, `|f j x| <= C*b j) ->
  (forall j x y, `|f j x-f j y| <= r x y*b j) ->
  exists u : X -> R^o, Uniform f u /\ norm_class_zero NX NS setT u /\
    (forall x, ~ K x -> u x=0) /\
    (forall x, `|u x| <= C*A) /\ (forall x y, `|u x-u y| <= r x y*A).
Proof.
move=> hC hOff hc hb hSup hHolder.
have hPoint x : exists b : R, forall eps, 0 < eps -> exists j : nat,
    forall n, (j <= n)%N -> `|f n x-b| < eps.
  apply: nu_real_cauchy_limit=> eps he.
  have [j hj] := hc eps he.
  by exists j=> n k hn hk; exact: hj n k hn hk x.
have [u hU] := choice hPoint.
have hUL : Uniform f u.
  move=> eps he.
  have [j hj] := hc (eps/2) ltac:(by rewrite divr_gt0 ?ltr0n).
  exists j=> n hn x.
  have [k hk] := hU x (eps/2) ltac:(by rewrite divr_gt0 ?ltr0n).
  pose i := maxn j k.
  have h1 := hj n i hn (leq_maxl _ _) x.
  have h2 := hk i (leq_maxr _ _).
  have e : f n x-u x=(f n x-f i x)+(f i x-u x) by rewrite addrA subrK.
  rewrite e; apply: le_lt_trans (ler_normD _ _) _.
  by rewrite [eps]splitr; exact: ltrD h1 h2.
exists u; split=> //.
split.
- apply: (@norm_uniform_limit_class_zero R X R^o NX NS GS setT f u hC)=> eps he.
  have [j hj] := hUL eps he.
  by exists j=> n hn x _; exact: hj n hn x.
have hLim x : Lim (fun j => f j x) (u x) := real_error_extended_order_limit (hU x).
split.
- move=> x hx.
  have h0 : Lim (fun _ => (0:R)) 0 := real_constant_order_limit 0.
  have h : (fun j => (f j x)%:E) = (fun _ => (0:R)%:E) by apply: funext=> j; rewrite hOff.
  have hEq := hLim x.
  rewrite h in hEq.
  exact: (EFin_inj (extended_order_limit_unique hEq h0)).
split.
- move=> x.
  exact: (@giusti_3_9_real_limit_inequality (fun j => `|f j x|) (fun j => C*b j) _ _
    (@real_sequence_limit_absolute R _ _ (hLim x)) (@real_scalar_order_limit R b A C hb) (fun j => hSup j x)).
move=> x y.
exact: (@giusti_3_9_real_limit_inequality (fun j => `|f j x-f j y|) (fun j => r x y*b j) _ _
  (@real_sequence_limit_absolute R _ _ (@real_sequence_limit_subtract R _ _ _ _ (hLim x) (hLim y)))
  (@real_scalar_order_limit R b A (r x y) hb) (fun j => hHolder j x y)).
Qed.
End SobolevMorreyUniformLimit.
