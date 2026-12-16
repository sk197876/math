(** OpenAI (2026), Lemma 8.1. The two collars in the squared distance. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From OpenAI2026aer Require Import RadialKernel RadialWeights.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCollarDepth.
Variable R : realType.


(** Source for [aer_inward_depth]: blueprint in:collar.
    The argument is the squared distance from the centre. *)
Definition aer_inward_depth (r s : R) := 1-s/r^+2.

Local Notation depth := aer_inward_depth.

(** Source for [aer_inward_depth_identity]: blueprint eq:in:radialfield. *)
Lemma aer_inward_depth_identity (r s : R) :
  0 < r -> depth r s * r^+2 = r^+2-s.
Proof.
move=> rp.
by rewrite /aer_inward_depth mulrBl mul1r divfK ?gt_eqF ?exprn_gt0.
Qed.

(** Source for [aer_inward_depth_bounds]: blueprint in:collar.
    Use a single cutoff profile equal to one up to two and
    zero from three onwards, at each of the two depth scales. *)
Lemma aer_inward_depth_bounds (r rho h : R) :
  0 < r -> 0 <= rho -> 0 <= h -> 4*h <= 1 ->
  (r-rho <= h*r -> depth r (rho^+2) <= 2*h) /\
  (2*h*r <= r-rho -> 3*h <= depth r (rho^+2)).
Proof.
move=> rp rn hn small.
have high := aer_inward_depth_identity (rho^+2) rp.
have sq := exprn_gt0 2 rp.
split=> le; rewrite -(ler_pM2r sq) high.
- have same : r^+2-rho^+2 = 2*r*(r-rho) - (r-rho)^+2 by ring.
  have step := ler_wpM2l (mulr_ge0 (ler0n R 2) (ltW rp)) le.
  have eqn : 2*h*r^+2 = 2*r*(h*r) by ring.
  rewrite same eqn.
  by apply: (le_trans _ step); rewrite lerBlDr lerDl sqr_ge0.
have lo : rho <= r-2*h*r by lra.
have hi := lerXn2r 2 rn (le_trans rn lo) lo.
have slack : 0 <= 1-4*h by rewrite subr_ge0.
have extra := mulr_ge0 (mulr_ge0 hn slack) (sqr_ge0 r).
have same : r^+2-3*h*r^+2 = (r-2*h*r)^+2 + h*(1-4*h)*r^+2 by ring.
lra.
Qed.

(** Source for [aer_inward_inner_radius]: blueprint eq:in:radialfield.
    On the wider collar the scaled squared radius is at least
    one half. *)
Lemma aer_inward_inner_radius (r s h : R) :
  0 < r -> 8*h <= 1 -> depth r s <= 4*h -> r^+2 <= 2*s.
Proof.
move=> rp small high.
have le : 2*depth r s <= 1 by lra.
have step := ler_wpM2r (sqr_ge0 r) le.
rewrite -mulrA (aer_inward_depth_identity _ rp) mul1r in step.
lra.
Qed.

(** Source for [aer_inward_thin_radius]: blueprint eq:in:thinmass.
    The thin region lies where the wider cutoff is constant. *)
Lemma aer_inward_thin_radius (r s h : R) :
  0 < r -> 0 <= h -> 8*h <= 1 -> depth r s <= 4*h^+2 ->
  depth r s <= h /\ r^+2-s <= 16*h^+2*s.
Proof.
move=> rp hn small high.
have le : 4*h^+2 <= h by rewrite expr2; nra.
have hi : depth r s <= 4*h by lra.
have half := @aer_inward_inner_radius r s h rp small hi.
split; first exact (le_trans high le).
have lo : r^+2 <= 4*s by have := sqr_ge0 r; lra.
rewrite -(aer_inward_depth_identity _ rp).
apply: (le_trans (ler_wpM2r (sqr_ge0 r) high)).
apply: (le_trans (ler_wpM2l (mulr_ge0 (ler0n R 4) (sqr_ge0 h)) lo)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

Variables (p : nat) (r h : R) (f : R -> R).
Hypotheses (rp : 0 < r) (hp : 0 < h) (small : 8*h <= 1)
  (span : forall t, 0 <= f t <= 1)
  (one : forall t, t <= 2 -> f t = 1)
  (zero : forall t, 3 <= t -> f t = 0).

(** Source for [aer_inward_cut]: blueprint in:collar.
    Apply the same profile at depths h and h squared. *)
Definition aer_inward_cut (s : R) := f (depth r s/h).

(** Source for [aer_inward_thin]: blueprint in:collar.
    The argument h denotes the wider relative depth. *)
Definition aer_inward_thin (s : R) :=
  f (depth r s/h^+2) * aer_phi p r s.

(** Source for [aer_inward_bulk]: blueprint eq:in:bulkvariation.
    Both multipliers use the same two radial weights. *)
Definition aer_inward_bulk (s : R) := aer_phi p r s - aer_inward_thin s.

(** Source for [aer_inward_cut_regions]: blueprint in:collar.
    In the ordinary radial distance the two endpoints of the
    transition have relative depths h and twice h. *)
Lemma aer_inward_cut_regions (rho : R) :
  0 <= rho ->
  (r-rho <= h*r -> aer_inward_cut (rho^+2) = 1) /\
  (2*h*r <= r-rho -> aer_inward_cut (rho^+2) = 0).
Proof.
move=> rn.
have sh : 4*h <= 1 by move: small; lra.
have [near0 far0] := aer_inward_depth_bounds rp rn (ltW hp) sh.
split=> le; rewrite /aer_inward_cut.
- apply: one; by rewrite ler_pdivrMr // near0.
apply: zero; by rewrite ler_pdivlMr // far0.
Qed.

(** Source for [aer_inward_split_bounds]: blueprint in:collar.
    The two parts are nonnegative. *)
Lemma aer_inward_split_bounds (s : R) :
  0 <= s -> 0 <= aer_inward_thin s <= aer_phi p r s /\
    0 <= aer_inward_bulk s <= aer_phi p r s.
Proof.
move=> sn.
have [lo hi] := andP (@span (depth r s/h^+2)).
have wn := (andP (aer_phi_bounds p r sn)).1.
have low := mulr_ge0 lo wn.
have high := ler_wpM2r wn hi.
rewrite mul1r in high.
by rewrite /aer_inward_bulk /aer_inward_thin low high subr_ge0 high lerBlDr lerDl.
Qed.

(** Source for [aer_inward_thin_support]: blueprint eq:in:thinmass.
    On the support of the thin weight the outer cutoff is one. *)
Lemma aer_inward_thin_support (s : R) :
  (0 < p)%N -> 0 < aer_inward_thin s ->
  [ /\ 0 < depth r s <= 4*h^+2, r^+2-s <= 16*h^+2*s &
    aer_inward_cut s = 1 ].
Proof.
move=> pp pos.
have low : 0 < depth r s.
  rewrite /aer_inward_depth subr_gt0 ltr_pdivrMr ?exprn_gt0 // mul1r.
  rewrite ltNge; apply/negP=> hi.
  by rewrite /aer_inward_thin (aer_phi_outside pp rp hi) mulr0 ltxx in pos.
have high : depth r s <= 4*h^+2.
  have test : depth r s/h^+2 < 3.
    rewrite ltNge; apply/negP=> hi.
    by rewrite /aer_inward_thin (@zero _ hi) mul0r ltxx in pos.
  rewrite ltr_pdivrMr ?exprn_gt0 // in test.
  have := sqr_ge0 h; lra.
have [slim thin] := aer_inward_thin_radius rp (ltW hp) small high.
split=> //; first by rewrite low high.
apply: one; rewrite ler_pdivrMr //; move: hp; lra.
Qed.

(** Source for [aer_inward_bulk_support]: blueprint eq:in:bulkvariation.
    The centres of the covering balls have depth at least h squared. *)
Lemma aer_inward_bulk_support (rho : R) :
  0 <= rho -> 0 < aer_inward_bulk (rho^+2) -> h^+2*r < r-rho.
Proof.
move=> rn pos; rewrite ltNge; apply/negP=> le.
have small2 : 4*h^+2 <= 1 by rewrite expr2; move: hp small; nra.
have step := (aer_inward_depth_bounds rp rn (sqr_ge0 h) small2).1 le.
have high : depth r (rho^+2)/h^+2 <= 2 by rewrite ler_pdivrMr ?exprn_gt0.
by rewrite /aer_inward_bulk /aer_inward_thin (@one _ high) mul1r subrr ltxx in pos.
Qed.
End InwardCollarDepth.
