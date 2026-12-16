(** OpenAI (2026), Proposition 7.4, blueprint ce:weights.
    Comparison of the radial weights by the distance to the boundary. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ring lra.
From OpenAI2026aer Require Import RadialWeights RadialKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PayingWeights.
Variable R : realType.
Variable r : R.
Local Notation base t := (Num.max 0 (1-t^+2/r^+2)).
Hypothesis rp : 0 < r.

(** Source for [aer_boundary_weight]: blueprint ce:weights,
    eq:ce:payingweights. The radial polynomial before taking powers
    lies between the relative depth and twice the relative depth. *)
Lemma aer_boundary_weight (x : R) :
  0 <= x <= r -> (r-x)/r <= base x <= 2*((r-x)/r).
Proof.
move=> /andP[x0 xr].
have nn : 0 <= r-x by rewrite subr_ge0.
have le : x^+2/r^+2 <= 1 by rewrite ler_pdivrMr ?exprn_gt0 // mul1r;
  exact (lerXn2r 2 x0 (ltW rp) xr).
have d0 : 0 <= 1-x^+2/r^+2 by rewrite subr_ge0.
rewrite (max_r d0).
have eqn : 1-x^+2/r^+2 = (r-x)/r*(1+x/r).
  by field; rewrite (gt_eqF rp).
have a0 := divr_ge0 nn (ltW rp).
have b0 := divr_ge0 x0 (ltW rp).
have b1 : x/r <= 1 by rewrite ler_pdivrMr // mul1r.
rewrite eqn; apply/andP; split.
- by rewrite ler_peMr // lerDl.
rewrite [2*_]mulrC; apply: ler_wpM2l=> //.
by lra.
Qed.

(** Source for [aer_inward_weights]: blueprint ce:weights,
    eq:ce:payingweights. The first point belongs to the inward ball,
    the second to the cell. The depth at the first is at least half
    the depth at the second, and at least u times the scale ell. *)
Theorem aer_inward_weights (x y u ell : R) (p : nat) :
  0 <= x <= r -> 0 <= y <= r -> 0 < u -> 0 < ell ->
  (r-y)/2 <= r-x -> u*ell <= r-x -> (2 <= p)%N ->
  [ /\ (1/4)^+p*aer_phi p r (y^+2) <= aer_phi p r (x^+2),
    (1/4)^+p.-1*aer_psi p r (y^+2) <= aer_psi p r (x^+2) &
    u^+p.-1*(ell/r)^+p.-1 <= aer_psi p r (x^+2) ].
Proof.
move=> xx yy up ep deep inward p2.
have /andP[lo _] := aer_boundary_weight xx.
have /andP[_ hi] := aer_boundary_weight yy.
have nonneg : 0 <= 1/4 * base y by rewrite mulr_ge0 ?divr_ge0 // le_max lexx.
have ratio : 1/4 * base y <= base x.
  apply: (le_trans _ lo).
  have q0 : 0 <= (1/4:R) by rewrite divr_ge0.
  apply: (le_trans (ler_wpM2l q0 hi)).
  have e : 1/4 * (2*((r-y)/r)) = ((r-y)/2)/r by field; rewrite (gt_eqF rp).
  by rewrite e ler_pM2r ?invr_gt0.
have cmp j : (1/4)^+j*aer_phi j r (y^+2) <= aer_phi j r (x^+2).
  rewrite /aer_phi /aer_radial_kernel -exprMn.
  exact (lerXn2r j nonneg (le_trans nonneg ratio) ratio).
have p1 : 1 <= (2 * p%:R:R).
  have h : (2:R) <= p%:R by rewrite ler_nat.
  by lra.
split; first exact (cmp p).
- rewrite /aer_psi mulrCA; exact (ler_wpM2l (le_trans ler01 p1) (cmp p.-1)).
have h : u*(ell/r) <= base x.
  apply: (le_trans _ lo); by rewrite mulrA ler_pM2r ?invr_gt0.
have pos := mulr_ge0 (ltW up) (divr_ge0 (ltW ep) (ltW rp)).
rewrite /aer_psi /aer_phi /aer_radial_kernel -exprMn.
apply: (le_trans (lerXn2r p.-1 pos (le_trans pos h) h)).
by rewrite ler_peMl ?exprn_ge0 ?(le_trans pos h).
Qed.

End PayingWeights.
