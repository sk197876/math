(** Giusti (2003), section 10.3, proof of Theorems 10.10 and 10.11,
    p. 365. Fix the inner-radius ratio first. Reduce the outer radius
    until the coefficient oscillation gives the required contraction.
    Apply Lemma 7.3 to the resulting one-step estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals lra ring.
From Federer Require Import RealPower RealPowerSuccessor RealPowerContinuity.
From Giusti2003 Require Import CampanatoRadiusDecay.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCampanatoFrozenIteration.
Variable R : realType.

(** Source for [giusti_10_11_choose_inner_ratio]: fixing a ratio
    so the constant-coefficient decay is smaller than the target
    geometric weight. Giusti (2003), p. 365, proof of Theorem 10.11. *)
Lemma giusti_10_11_choose_inner_ratio (C d delta : R) :
  0 <= C -> delta < d ->
  exists tau : R, 0 < tau < 1 /\
    C*real_power tau d <= real_power tau delta / 2.
Proof.
move=> hC hD.
pose g := d-delta.
have hg : 0 < g by rewrite /g subr_gt0.
have h2 : (0:R) < 2 by rewrite ltr0n.
have hC1 : 0 < C+1 by lra.
pose x := (2*(C+1))^-1.
have hx : 0 < x by rewrite /x invr_gt0 mulr_gt0.
have hC2 : 0 < 2*(C+1) := mulr_gt0 h2 hC1.
have hx1 : x < 1.
  rewrite /x -div1r (ltr_pdivrMr _ _ hC2) mul1r.
  lra.
pose tau := real_power x g^-1.
have ht : 0 < tau := real_power_strictly_positive g^-1 hx.
have ht1 : tau < 1.
  rewrite -(real_power_one_base g^-1).
  exact: (@real_power_strict_monotone R x 1 g^-1 (ltW hx) hx1 ltac:(by rewrite invr_gt0)).
exists tau; split; first by rewrite ht ht1.
have hg0 : real_power tau g = x := @real_power_inverse_power R x g (ltW hx) hg.
have eD : real_power tau d = real_power tau delta*x.
  rewrite -hg0 -real_power_add_exponents_positive // /g addrC subrK.
  by [].
have hHalf : C*x <= (2:R)^-1.
  rewrite /x ler_pdivrMr // mulrA mulVf ?pnatr_eq0 // mul1r.
  by rewrite lerDl.
have eL : C*real_power tau d = C*x*real_power tau delta by rewrite eD; ring.
have eR : real_power tau delta/2 = (2:R)^-1*real_power tau delta by rewrite mulrC.
rewrite eL eR.
exact (@ler_wpM2r R (real_power tau delta) (real_power_nonnegative tau delta) (C*x) (2:R)^-1 hHalf).
Qed.

Variables (omega : R -> R) (C d beta outer : R).

(** Source for [giusti_10_11_decay_from_frozen_comparison]: the
    passage from (10.44) to the local Morrey estimate, using the
    already-checked Lemma 7.3. Giusti (2003), pp. 364–365.
    The chosen radius and constant are uniform in the solution. *)
Theorem giusti_10_11_decay_from_frozen_comparison :
  0 <= C -> 0 < beta -> beta < d -> 0 < outer ->
  (forall epsilon : R, 0 < epsilon -> exists s : R, 0 < s /\
    forall r, 0 < r -> r < s -> omega r^+2 <= epsilon) ->
  exists radius K : R, 0 < radius /\ radius <= outer /\
    forall (phi : R -> R) B, 0 <= B ->
      (forall r, 0 < r -> 0 <= phi r) ->
      (forall r t, 0 < t -> t <= r -> phi t <= phi r) ->
      (forall r t, 0 < t -> t <= r -> r < outer ->
        phi t <= C*(real_power (t/r) d+omega r^+2)*phi r+B*real_power r beta) ->
      forall r t, 0 < t -> t < r -> r < radius ->
        phi t <= K*(real_power (t/r) beta*phi r+B*real_power t beta).
Proof.
move=> hC hb hbd hOuter hMod.
pose delta := (beta+d)/2.
have hbD : beta < delta by rewrite /delta; lra.
have hDd : delta < d by rewrite /delta; lra.
have [tau [/andP[ht ht1] hFixed]] := @giusti_10_11_choose_inner_ratio C d delta hC hDd.
pose eps := (real_power tau delta/2)/(C+1).
have hC1 : 0 < C+1 by lra.
have hp : 0 < real_power tau delta := real_power_strictly_positive delta ht.
have he : 0 < eps by rewrite /eps !divr_gt0 // ltr0n.
have [s [hs hS]] := hMod eps he.
pose radius := Order.min s outer.
have hRad : 0 < radius by rewrite /radius lt_min hs hOuter.
have hOut : radius <= outer by rewrite /radius ge_min lexx orbT.
have hRs : radius <= s by rewrite /radius ge_min lexx.
exists radius,(@giusti_7_3_decay_constant R 1 tau delta beta); split; first exact hRad.
split; first exact hOut.
move=> phi B hB hPhi hMono hEstimate.
have hStep r : 0 < r -> r < radius ->
    phi (tau*r) <= real_power tau delta*phi r+B*real_power r beta.
  move=> hr hrr.
  have htR : 0 < tau*r by rewrite mulr_gt0.
  have hL : tau*r <= r by rewrite -{2}(mul1r r) (ler_pM2r hr); exact: ltW ht1.
  have hi := hEstimate r (tau*r) htR hL (lt_le_trans hrr hOut).
  have eTau : (tau*r)/r = tau by rewrite -mulrA divff ?mulr1 ?gt_eqF.
  rewrite eTau in hi.
  have h0 := hS r hr (lt_le_trans hrr hRs).
  have h1 := ler_wpM2l hC h0.
  have h2 : C*eps <= real_power tau delta/2.
    pose q := real_power tau delta/2.
    have eLeft : C*eps = (C*q)/(C+1) by rewrite /eps /q mulrA.
    change (C*eps <= q).
    rewrite eLeft (ler_pdivrMr _ _ hC1) [q*(C+1)]mulrC.
    apply: ler_wpM2r; last by rewrite lerDl.
    exact: divr_ge0 (ltW hp) (ler0n R 2).
  have hC2 : C*(real_power tau d+omega r^+2) <= real_power tau delta.
    rewrite mulrDr.
    have h := lerD hFixed (le_trans h1 h2).
    have e : real_power tau delta/2+real_power tau delta/2=real_power tau delta.
      by field.
    by rewrite e in h.
  exact: le_trans hi (lerD (ler_wpM2r (hPhi r hr) hC2) (lexx _)).
have hBetween r k t : 0 < r -> r < radius ->
    tau^+k.+1*r < t -> t < tau^+k*r -> phi t <= 1*phi (tau^+k*r).
  move=> hr _ ht0 htA.
  have ht' := lt_trans (mulr_gt0 (exprn_gt0 _ ht) hr) ht0.
  by rewrite mul1r; exact: hMono _ _ ht' (ltW htA).
exact: (@giusti_7_3_radius_decay R phi 1 tau delta beta B radius ht ht1 hb hbD hB hPhi hStep hBetween).
Qed.
End BoundaryCampanatoFrozenIteration.
