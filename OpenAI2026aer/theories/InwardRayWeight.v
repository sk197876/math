(** OpenAI (2026), Lemma 8.1. Weights on a ray through the thin collar. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From OpenAI2026aer Require Import RadialKernel RadialWeights InwardCollarDepth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardRayWeight.
Variable R : realType.
Local Notation depth := (@aer_inward_depth R).


(** Source for [aer_inward_ray_width]: blueprint eq:in:radialfield.
    The squared distances for the two parameters lie in an
    interval of length four times h. The scaled squared radius
    of the starting point is at least one half. *)
Lemma aer_inward_ray_width (a h t u : R) :
  1 <= 2*a -> 1 <= t -> 1 <= u ->
  0 <= 1-t^+2*a <= 4*h -> 0 <= 1-u^+2*a <= 4*h ->
  `|t-u| <= 4*h.
Proof.
move=> high tp up /andP[tn th] /andP[un uh].
have an : 0 <= a by lra.
have su : 2 <= t+u by lra.
have low := le_trans high (ler_wpM2r an su).
have diff : (t-u)*((t+u)*a) = t^+2*a-u^+2*a by ring.
have le := ler_wpM2l (normr_ge0 (t-u)) low.
rewrite mulr1 in le.
apply: (le_trans le).
rewrite -(ger0_norm (le_trans ler01 low)) -normrM diff ler_norml.
by apply/andP; split; lra.
Qed.

(** Source for [aer_inward_ray_support]: blueprint eq:in:radialfield.
    Only a short interval of dilations can meet the support
    of the source. *)
Lemma aer_inward_ray_support (r s h t u : R) :
  0 < r -> r^+2 <= 2*s -> 1 <= t -> 1 <= u ->
  0 <= depth r (t^+2*s) <= 4*h -> 0 <= depth r (u^+2*s) <= 4*h ->
  `|t-u| <= 4*h.
Proof.
move=> rp high tp up.
have low : 1 <= 2*(s/r^+2).
  by rewrite mulrA ler_pdivlMr ?exprn_gt0 // mul1r.
rewrite /aer_inward_depth -(mulrA (t^+2)) -(mulrA (u^+2)).
exact (aer_inward_ray_width low tp up).
Qed.

(** Source for [aer_inward_phi_ray]: blueprint in:collar.
    The radial weight decreases along each ray. *)
Lemma aer_inward_phi_ray (p : nat) (r s t : R) :
  0 <= s -> 1 <= t ->
  aer_phi p r (t^+2*s) <= aer_phi p r s.
Proof.
move=> sn tp.
have high := lerXn2r 2 (ler01 : (0:R) <= 1) (le_trans ler01 tp) tp.
have line := ler_wpM2r sn high.
rewrite expr1n mul1r in line.
have inv : 0 <= (r^+2)^-1 by rewrite invr_ge0 sqr_ge0.
have le := ler_wpM2r inv line.
have lhs : 0 <= Num.max 0 (depth r (t^+2*s)) by rewrite le_max lexx.
have rhs : 0 <= Num.max 0 (depth r s) by rewrite le_max lexx.
apply: (lerXn2r p lhs rhs).
rewrite ge_max rhs /= le_max; apply/orP; right.
by rewrite /aer_inward_depth lerD2l lerN2.
Qed.

(** Source for [aer_inward_phi_collar]: blueprint eq:in:radialfield.
    Compare a thin weight with a weight on the transition
    region of the wider cutoff. *)
Lemma aer_inward_phi_collar (p : nat) (r s y h : R) :
  0 <= h -> h <= depth r s -> depth r y <= 4*h^+2 ->
  aer_phi p r y <= (4*h)^+p * aer_phi p r s.
Proof.
move=> hn wide thin.
have low : h <= Num.max 0 (depth r s) by rewrite le_max wide orbT.
have rhs := mulr_ge0 (mulr_ge0 (ler0n R 4) hn) (le_trans hn low).
have lhs : 0 <= Num.max 0 (depth r y) by rewrite le_max lexx.
rewrite /aer_phi /aer_radial_kernel -exprMn.
apply: (lerXn2r p lhs rhs).
rewrite ge_max rhs /=; apply: (le_trans thin).
rewrite expr2 mulrA.
exact (ler_wpM2l (mulr_ge0 (ler0n R 4) hn) low).
Qed.
End InwardRayWeight.
