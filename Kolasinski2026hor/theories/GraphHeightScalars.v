(** MK2, Lemma 5.4. The horizontal displacement estimate and the
    last Cauchy--Schwarz inequality in the comparison of the heights. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Lemma mk2_5_4_split_height_scalars (R : realType) (u v a gamma : R) :
  0<=u -> 0<=v -> 0<=a -> 0<=gamma -> a^+2 = u^+2+v^+2 -> u<=gamma*v ->
  let W := Num.sqrt (1+gamma^+2) in
  [ /\ u<=gamma*W^-1*a, W*u<=gamma*a & v+gamma*u<=W*a ].
Proof.
move=> hu hv ha hG hSq hUV W.
have hSum : 0<1+gamma^+2 by have := sqr_ge0 gamma; lra.
have hW : 0<W by rewrite /W sqrtr_gt0.
have hWS : W^+2 = 1+gamma^+2 by rewrite /W sqr_sqrtr ?ltW.
have hUV2 := lerXn2r 2%N hu (mulr_ge0 hG hv) hUV.
rewrite exprMn in hUV2.
have hU : W*u<=gamma*a.
  rewrite -(@ler_pXn2r R 2%N isT (W*u) (gamma*a) (mulr_ge0 (ltW hW) hu) (mulr_ge0 hG ha)).
  rewrite !exprMn hWS hSq mulrDr mulrDl mul1r.
  by rewrite [u^+2+_]addrC lerD2l.
split.
- have hE : gamma*W^-1*a = (gamma*a)/W by ring.
  by rewrite hE ler_pdivlMr // [u*W]mulrC.
- exact hU.
- rewrite -(@ler_pXn2r R 2%N isT (v+gamma*u) (W*a)
    (addr_ge0 hv (mulr_ge0 hG hu)) (mulr_ge0 (ltW hW) ha)).
  rewrite exprMn hWS hSq.
  have h := sqr_ge0 (u-gamma*v).
  nra.
Qed.
