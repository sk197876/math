(** Federer (1969), 5.2.4, p. 538, the scalar majorant of the
    vector Taylor remainder at each parameter value. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring.
From Federer Require Import InnerProductUP InnerNorm ScalarTaylorWeights.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [sobolev_taylor_remainder_pointwise]: the pointwise
    remainder term in Federer 5.2.4, p. 538, after transferring the
    factorial from the Stieltjes weight to the differential. The
    remaining scalar factor is (N (1-t)^(N-1)). *)
Lemma sobolev_taylor_remainder_pointwise (R : realType)
    (Y : lmodType R) (B : Y -> Y -> R) (hB : is_inner_product B)
    k (t K g : R) (z : Y) :
  t <= 1 ->
  inner_norm hB (((k.+1`!)%:R)^-1 *: z) <= K*g ->
  inner_norm hB (scalar_taylor_weight k t *: z) <=
    k.+1%:R * K * ((1-t)^+k * g).
Proof.
move=> ht hG.
have hs : 0 <= 1-t by rewrite subr_ge0.
have hPower : 0 <= (1-t)^+k := exprn_ge0 k hs.
have hFact : 0 <= (((k.+1`!)%:R)^-1 : R) by rewrite invr_ge0 ler0n.
have hW : 0 <= scalar_taylor_weight k t by rewrite /scalar_taylor_weight divr_ge0 ?ler0n.
have hScale : 0 <= (k.+1%:R : R) * (1-t)^+k by rewrite mulr_ge0 ?ler0n.
have hBnd := ler_wpM2l hScale hG.
rewrite inner_normZ (ger0_norm hFact) in hBnd.
rewrite inner_normZ (ger0_norm hW).
have hId : k.+1%:R * (1-t)^+k * (((k.+1`!)%:R)^-1 * inner_norm hB z) =
    scalar_taylor_weight k t * inner_norm hB z.
  rewrite /scalar_taylor_weight -factorial_successor_ratio; ring.
have hId' : k.+1%:R * (1-t)^+k * (K*g) =
    k.+1%:R * K * ((1-t)^+k * g) by ring.
by rewrite hId hId' in hBnd.
Qed.
