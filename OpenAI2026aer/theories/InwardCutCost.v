(** OpenAI (2026), Lemma 8.1. The cost of the local test with the normal displacement. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

From OpenAI2026aer Require Import MeanHeightBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section InwardCutCost.
Variable R : realType.
Variables (m k B D : R).
Local Notation C := (1+2 * m*k^+2+B^+2).
Local Notation W := (1+2*B^+2).


(** Source for [aer_inward_cut_cost]: blueprint eq:in:localdensity.
    Here D bounds the scaled derivative of the square of the
    cut-off divided by the cut-off itself. *)
Definition aer_inward_cut_cost := 8*C+8*D^+2+W.

(** Source for [aer_inward_cut_positive]: blueprint eq:in:localdensity. *)
Lemma aer_inward_cut_positive :
  0 <= m -> 0 <= aer_inward_cut_cost.
Proof.
move=> mn.
have cn : 0 <= C := addr_ge0 (addr_ge0 ler01
  (mulr_ge0 (mulr_ge0 (ler0n R 2) mn) (sqr_ge0 k))) (sqr_ge0 B).
have wn : 0 <= W := addr_ge0 ler01 (mulr_ge0 (ler0n R 2) (sqr_ge0 B)).
exact (addr_ge0 (addr_ge0 (mulr_ge0 (ler0n R 8) cn) (mulr_ge0 (ler0n R 8) (sqr_ge0 D))) wn).
Qed.

(** Source for [aer_inward_cut_mixed]: blueprint eq:in:localdensity.
    Young's inequality costs one quarter of the weighted tilt. *)
Lemma aer_inward_cut_mixed (e x v u f : R) :
  v^+2 = 2*e -> `|f| <= D*x*v*u ->
  -(x^+2*e/4+2*D^+2*u^+2) <= f.
Proof.
move=> dist mixed.
have low := ler_norm (-f); rewrite normrN in low.
have bound := sqr_ge0 (x*v-4*D*u).
have eqn : (x*v-4*D*u)^+2 =
    x^+2*v^+2-8*(D*x*v*u)+16*D^+2*u^+2 by ring.
by rewrite eqn dist in bound; lra.
Qed.

(** Source for [aer_inward_cut_trace]: blueprint eq:in:localdensity.
    Apply the normal trace bound with the square of the
    height divided by the square of the cell radius. *)
Lemma aer_inward_cut_trace (e x z h q j u : R) :
  0 <= m -> 0 <= e -> 0 <= x <= 1 ->
  4*k*z <= 1 -> z^+2 <= u^+2 -> h^+2 <= B^+2*u^+2 ->
  `|q| <= h*z ->
  `|j-(e-q)| <= m*(2*(k*z)^+2)+2*(k*z)*e ->
  x^+2*e/2-2*C*u^+2 <= x^+2*j.
Proof.
move=> mn en /andP[xn x1] small close high mean trace.
have raw := aer_mean_height_trace mn (sqr_ge0 B) (sqr_ge0 u) en small high mean trace.
have cn : 0 <= C := addr_ge0 (addr_ge0 ler01
  (mulr_ge0 (mulr_ge0 (ler0n R 2) mn) (sqr_ge0 k))) (sqr_ge0 B).
have price := mulr_ge0 cn (addr_ge0 (sqr_ge0 z) (sqr_ge0 u)).
have lim := lerXn2r 2 xn ler01 x1; rewrite expr1n in lim.
have le := ler_piMl price lim.
have hi := ler_wpM2l cn close.
have low := ler_wpM2l (sqr_ge0 x) raw.
rewrite mulrBr in low.
have scale : x^+2*(e/2) = x^+2*e/2 by ring.
rewrite scale in low.
have eqn : C*(z^+2+u^+2) = C*z^+2+C*u^+2 by ring.
clear trace mean raw price small high cn lim.
lra.
Qed.

(** Source for [aer_inward_cut_reference]: blueprint eq:in:localdensity.
    The reference charge contains the height, the mean curvature
    and the normal derivative of the mean curvature. *)
Lemma aer_inward_cut_reference (z h t u : R) (curved : bool) :
  0 <= z -> 0 <= h -> 0 <= t -> z <= u -> h+t <= B*u ->
  (if curved then z^+2+h^+2+t^+2 else 0) <= W*u^+2.
Proof.
move=> zn hn tn close high.
case: curved; last exact (mulr_ge0 (addr_ge0 ler01
  (mulr_ge0 (ler0n R 2) (sqr_ge0 B))) (sqr_ge0 u)).
have a := lerXn2r 2 zn (le_trans zn close) close.
have b := lerXn2r 2 hn (le_trans (addr_ge0 hn tn) high) (ltac:(by lra) : h <= B*u).
have c := lerXn2r 2 tn (le_trans (addr_ge0 hn tn) high) (ltac:(by lra) : t <= B*u).
by rewrite exprMn in b c; rewrite mulrDl mul1r; lra.
Qed.

(** Source for [aer_inward_cut_pointwise]: blueprint eq:in:localdensity.
    Add the reference charge only on the inner cell. The
    number a is the value of its characteristic function. *)
Theorem aer_inward_cut_pointwise (e x z h q j v u f w a : R) :
  0 <= m -> 0 <= e -> 0 <= x <= 1 -> 0 <= a <= 1 -> a <= x^+2 ->
  4*k*z <= 1 -> z^+2 <= u^+2 -> h^+2 <= B^+2*u^+2 ->
  `|q| <= h*z ->
  `|j-(e-q)| <= m*(2*(k*z)^+2)+2*(k*z)*e ->
  v^+2 = 2*e -> `|f| <= D*x*v*u ->
  0 <= w -> w <= W*u^+2 ->
  a*e+a*w <= 4*(x^+2*j+f)+aer_inward_cut_cost*u^+2.
Proof.
move=> mn en test /andP[_ a1] ax small close high mean trace dist mixed wn ref.
have low := aer_inward_cut_trace mn en test small close high mean trace.
have term := aer_inward_cut_mixed dist mixed.
have ei := ler_wpM2r en ax.
have wi := le_trans (ler_piMl wn a1) ref.
have eqn : aer_inward_cut_cost*u^+2 = 8*(C*u^+2)+8*(D^+2*u^+2)+W*u^+2.
  by rewrite /aer_inward_cut_cost; ring.
rewrite eqn; clear mixed dist mean trace test small high close ax ref.
lra.
Qed.
End InwardCutCost.
