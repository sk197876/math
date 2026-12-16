(** OpenAI (2026), Proposition 5.4. The source coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessResetSource.
Variable R : realType.
Variables (I Z w h q d f C : R).
Local Notation r := (1+w*h).
Local Notation c := (4*r-2).

(** Source for [aer_excess_reset_single]: blueprint
    eq:ex:reset-algebra. For one well take
    alpha = 1 - 2w - wq, where q is the inverse square
    of the level. This leaves an extra coefficient 4wq
    after division by w. *)
Theorem aer_excess_reset_single :
    0 < I -> 0 <= Z -> 0 <= w <= 1/8 ->
    0 <= q -> 0 <= d -> 0 <= C -> C*d <= 1/4 -> C*(4*w) <= 1/4 ->
    h*I = d*Z-q*I -> `|f| <= C*I ->
    -((q*I+Z)/4) <= (h-c-(-2-q))*f.
Proof.
move=> ip zn /andP[wn w1] qn dn cn cd cw eqn.
rewrite ler_norml=> /andP[low _].
pose b := h-c-(-2-q).
have id0 : b*I = (1-4*w)*(d*Z)+4*w*(q*I).
  have e0 : b*I = (1-4*w)*(h*I)+q*I by rewrite /b; ring.
  by rewrite e0 eqn; ring.
have qn0 := mulr_ge0 qn (ltW ip).
have dn0 := mulr_ge0 dn zn.
have pn : 0 <= 1-4*w by lra.
have p1 : 1-4*w <= 1 by lra.
have bn : 0 <= b.
  rewrite -(ler_pM2r ip) mul0r id0.
  exact (addr_ge0 (mulr_ge0 pn dn0) (mulr_ge0 (mulr_ge0 (ler0n R 4) wn) qn0)).
have cap : b*I <= d*Z+4*w*(q*I) by rewrite id0 lerD2r; exact (ler_piMl dn0 p1).
apply: (le_trans _ (ler_wpM2l bn low)).
rewrite mulrN lerN2 mulrCA.
apply: (le_trans (ler_wpM2l cn cap)).
rewrite [C*(_+_)]mulrDr [C*(d*Z)]mulrA [C*(4*w*(q*I))]mulrA.
have first := ler_wpM2r zn cd.
have second := ler_wpM2r qn0 cw.
lra.
Qed.

Variables (a H G error : R).
Local Notation coeff := (h-c-a/64).

(** Source for [aer_excess_reset_multiple]: blueprint
    eq:ex:reset-algebra and eq:ex:transition.
    For several wells use alpha = 1 + wa/64.
    Its slope supplies the whole transition error. *)
Theorem aer_excess_reset_multiple :
    4 <= a -> 0 <= H -> 0 <= G -> 0 <= error ->
    -1/8 <= h <= 1/8 -> 7/8 <= r <= 9/8 ->
    40 <= a/64*G -> f+G*H <= error ->
    40*H-a*error <= coeff*f.
Proof.
move=> ap hn gn en /andP[hl hh] /andP[rl rh] take pay.
have cn : 0 <= -coeff by lra.
have small : -coeff <= a by lra.
have big : a/64 <= -coeff by lra.
have edge := le_trans take (ler_wpM2r gn big).
have loss := ler_wpM2r hn edge.
have cap := ler_wpM2r en small.
have main := ler_wpM2l cn pay.
rewrite [-coeff*(_+_)]mulrDr [-coeff*f]mulNr in main.
rewrite -[-coeff*G*H]mulrA in loss.
by lra.
Qed.
End ExcessResetSource.
