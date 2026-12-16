(** OpenAI (2026), Section 5.3.
    Apply the two pointwise estimates to the same body and tail. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From OpenAI2026aer Require Import ExcessGeometric ExcessGeometricTotal ExcessPointwise ExcessBody.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessDensity.
Variable R : realType.
Variables (m n : nat) (s g a j e b t w B d c : R).
Local Notation U := (aer_excess_geometric_budget s g a e b t).
Local Notation K := (@aer_excess_geometric_constant R n).
Local Notation J := (s^+2*(g*j)).
Local Notation M := (2*d*(g*a)+d*s^+2*(b*e)).
Local Notation cost := (s^+2*w).
Local Notation cutoff := ((m%:R+n%:R+2)*s^+2*t).


Local Notation price := (@aer_excess_multiplier_error R m n s g a j e b t w B d c).
Variables (r p h z x y f v i k u : R).
Local Notation far := (10*s^+2*(g*z)).
Local Notation core := (g*a*(r-j)+s^+2*g*h).

(** Source for [aer_excess_density]: blueprint eq:ex:moment-derivative
    and eq:pk:flux-lower. The logarithmic derivative of the
    clipped moment is explicit, also on the Gaussian tail. *)
Theorem aer_excess_density :
    0 < s -> 0 <= g -> 0 <= a <= s^+2 -> 0 <= j -> j <= e -> j <= n%:R ->
    r <= j*u^+2 -> 0 <= z -> 0 <= w -> 0 <= d -> 0 <= c ->
    g*(1+u^+2) <= b -> `|h-2*j| <= 10*j ->
    p = 2*(a/s^+2)*a -> a <= d*s^+2 \/ b <= w ->
    `|h-2*j| <= 2*c*j \/ z = j \/ b <= w ->
    `|x+(y+s^+2*v)-core| <= cutoff ->
    `|s^+2*v-(s^+2*(g*h)-2*s^+2*f)| <= cutoff ->
    `|i|+s^+2* `|k| <= K*B*U ->
    x+g* p+((y+i)+s^+2*(v+k)) <= 2*J+far+price /\
    2*J <= 2*s^+2*f+s^+2*(v+k)+far+price.
Proof.
move=> sp gn /andP[an ah] jn je j1 rad zn wn dn cn major global dot body near.
have ss := exprn_gt0 2 sp.
have time : p <= 2*s^+2.
  have le : a/s^+2 <= 1 by rewrite ler_pdivrMr // mul1r.
  rewrite dot; apply: (le_trans _ (ler_wpM2l (ler0n R 2) ah)).
  by apply: (ler_wpM2r an); rewrite -[leRHS]mulr1 ler_pM2l ?ltr0n.
have low : a <= d*s^+2 /\ p <= 2*d*a \/ b <= w.
  case: body=> [close|out]; last by right.
  left; split=> //.
  rewrite dot; apply: (ler_wpM2r an); apply: (ler_wpM2l (ler0n R 2)).
  by rewrite ler_pdivrMr.
have first := @aer_excess_body_value R n s g a j e u p r b w d
  gn an ah jn je j1 rad time wn dn major low.
have second := @aer_excess_body_trace R n s g j u h z b w c
  gn jn j1 zn wn cn major global near.
rewrite -[2*s^+2*(g*j)]mulrA in second.
have bn := le_trans (mulr_ge0 gn (addr_ge0 ler01 (sqr_ge0 u))) major.
have mn : 0 <= M := addr_ge0
  (mulr_ge0 (mulr_ge0 (ler0n R 2) dn) (mulr_ge0 gn an))
  (mulr_ge0 (mulr_ge0 dn (sqr_ge0 _)) (mulr_ge0 bn (le_trans jn je))).
exact (@aer_excess_pointwise R m n s g a j e b t w B d c r p h z x y f v i k
  mn (mulr_ge0 (sqr_ge0 _) wn) first second).
Qed.
End ExcessDensity.
