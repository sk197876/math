(** OpenAI (2026), Proposition 5.4. The strict comparison at equality. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From OpenAI2026aer Require Import ExcessReset ExcessResetGap ExcessResetSource
  ExcessRising.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessBarrierLaw.
Variable R : realType.
Variables (I D H U Z f Y R0 dI dU error : R).
Variables (u w p h q d a C G K : R).
Local Notation r := (1+w*h).
Local Notation c := (4*r-2).
Local Notation drift := ((u+h)*dI-2*h*I-dU-(u+p)*f).
Local Notation price := (10*H+error).

(** Source for [aer_excess_barrier_source]: blueprint
    eq:ex:transition and eq:ex:reset-algebra. The alternative
    records the coefficient used on each kind of stage. *)
Definition aer_excess_barrier_source :=
  (p = -2-q /\ H = 0 /\ 0 <= C /\ C*d <= 1/4 /\ C*(4*w) <= 1/4 /\
    `|f| <= C*I) \/
  (p = a/64 /\ 0 <= G /\ 40 <= a/64*G /\ f+G*H <= error).

(** Source for [aer_excess_barrier_law]: blueprint eq:ex:barrier-derivative.
    The lower tangent has the slope of the mass or the
    exponential slope. In either case the comparison has
    strictly positive lower right derivative at equality. *)
Theorem aer_excess_barrier_law :
    0 < I -> 0 <= Z <= I -> 0 <= H <= D -> 0 <= Y ->
    0 <= error -> a*error <= q*I/32 ->
    16 <= u -> 0 <= w <= 1/8 -> u*w = 1 ->
    4 <= a -> 0 < q <= 1/8 -> 0 <= d <= 1/8 -> 10 <= K ->
    h*I = d*Z-q*I -> w*U = I-(1+w* p)*Z ->
    f+D <= 2*I -> dU <= 2*D+price -> 4*w*D <= R0+4*w^+2*U+2*w*price ->
    (f+Y+R0 <= dI /\ 2*I-error <= D+Y+f) \/ dI = K*I ->
    aer_excess_barrier_source -> 0 < drift.
Proof.
move=> ip zs /andP[hn hd] yn en small big ww inv a0 /andP[qp q1] ds large.
move=> eqn same source up radial slope choice.
have [wn w1] := andP ww.
have [zn zi] := andP zs.
have [dn d1] := andP ds.
have pi := ltW ip.
have qn := ltW qp.
have sn := mulr_gt0 qp ip.
have one : 1 <= a by lra.
have low := ler_peMl en one.
have qi := ler_piMl pi (ltac:(by lra) : q <= 1).
have cheap : error <= I by lra.
have [hh rr] := @aer_excess_reset_slopes R I Z w h q d ip zs
  (introT andP (conj wn (ltac:(by lra) : w <= 1)))
  (introT andP (conj qn q1)) ds eqn.
have p0 : -3 <= p.
  clear - I D H U Z f Y R0 dI dU error u w p h q d a C G K choice q1 a0.
  case: choice=> [[-> _]|[-> _]]; lra.
case: slope=> [[first second]|free]; last first.
  rewrite free.
  apply: (@aer_excess_rising R I D H f dU error K u p h ip (le_trans hn hd)
    hd source up cheap large big p0 hh).
  clear - I D H U Z f Y R0 dI dU error u w p h q d a C G K choice qn a0 en low cheap hn sn small qi.
  case: choice=> [[-> _]|[-> [gn [_ pay]]]]; first by left; lra.
  right; split; first by lra.
  split; first by have := mulr_ge0 gn hn; lra.
  have le := ler_wpM2r en (ltac:(by lra) : a/64 <= a).
  lra.
have half : 1/2 <= 1+w* p.
  have le := ler_wpM2l wn p0.
  clear - I D H U Z f Y R0 dI dU error u w p h q d a C G K le w1.
  by rewrite mulrC in le; lra.
have gain := @aer_excess_reset_gap R I Z w p h q d pi zn ww
  (andP rr).1 half qn ds eqn.
have compare := @aer_excess_reset R I D H U Z f Y R0 dI dU error u w p h
  hn yn en big inv hh rr same first second up radial.
apply: (lt_le_trans _ compare).
destruct choice as [[pe [zero [cn [cd [cw pay]]]]]|[pe [gn [margin pay]]]].
- have le : -((q*I+Z)/4) <= (h-c-p)*f.
    rewrite pe.
    exact (@aer_excess_reset_single R I Z w h q d f C ip zn ww qn dn cn cd cw eqn pay).
  clear - I D H U Z f Y R0 dI dU error u w p h q d a C G K gain le sn zn low small zero.
  lra.
have le : 40*H-a*error <= (h-c-p)*f.
  rewrite pe.
  exact (@aer_excess_reset_multiple R w h f a H G error a0 hn gn en hh rr margin pay).
clear - I D H U Z f Y R0 dI dU error u w p h q d a C G K gain le sn zn low small.
lra.
Qed.
End ExcessBarrierLaw.
