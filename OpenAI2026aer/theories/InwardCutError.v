(** OpenAI (2026), Lemma 8.1. The added divergence on the wider collar. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From OpenAI2026aer Require Import RadialKernel RadialWeights InwardCollarDepth MeanCutoff InwardCutoffProfile.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCutError.
Variable R : realType.
Variables (f df : R -> R) (M : R).
Hypothesis profile : aer_inward_profile f df M.
Variables (p : nat) (r h : R).
Hypotheses (rp : 0 < r) (hp : 0 < h) (small : 8*h <= 1).
Local Notation depth := (aer_inward_depth r).
Local Notation mask := (aer_inward_cut r h f).
Local Notation rate := (aer_inward_cut_rate df r h).
Local Notation phi := (aer_phi p r).
Local Notation thin := (aer_inward_thin p r h f).
Local Notation bulk := (aer_inward_bulk p r h f).

(** Source for [aer_inward_cut_off]: blueprint eq:in:radialfield.
    The wider cutoff removes a neighbourhood of the centre. *)
Lemma aer_inward_cut_off (s : R) :
  4*h < depth s -> mask s = 0 /\ rate s = 0.
Proof.
move=> hi.
have lo : 3 <= depth s / h by rewrite ler_pdivlMr //; move: hp; lra.
have [v d] := aer_mean_outer (aer_inward_profile_cut profile) lo.
by rewrite /aer_inward_cut /aer_inward_cut_rate v d mul0r.
Qed.

(** Source for [aer_inward_cut_interval]: blueprint eq:in:radialfield.
    In the ordinary radial distance the error is confined to
    the interval between the prescribed two depths. *)
Lemma aer_inward_cut_interval (rho : R) :
  0 <= rho -> rate (rho^+2) <> 0 ->
  h*r < r-rho < 2*h*r.
Proof.
move=> rn nz.
have cut := aer_inward_profile_cut profile.
have sh : 4*h <= 1 by move: small; lra.
have [near0 far0] := aer_inward_depth_bounds rp rn (ltW hp) sh.
apply/andP; split; rewrite ltNge; apply/negP=> edge; apply: nz;
  rewrite /aer_inward_cut_rate.
- have lo : depth (rho^+2)/h <= 2 by rewrite ler_pdivrMr //; exact: near0.
  by rewrite (aer_inward_profile_inner profile lo) mul0r.
have hi : 3 <= depth (rho^+2)/h by rewrite ler_pdivlMr //; exact: far0.
by rewrite (aer_mean_outer cut hi).2 mul0r.
Qed.

(** Source for [aer_inward_cut_preserves]: blueprint eq:in:radialfield.
    Multiplication by the outer cutoff leaves the source unchanged. *)
Lemma aer_inward_cut_preserves (s : R) :
  (0 < p)%N -> 0 <= s -> mask s * thin s = thin s.
Proof.
move=> pp sn.
have cut := aer_inward_profile_cut profile.
have pos := (andP (@aer_inward_split_bounds R p r h f (aer_mean_range cut) s sn).1).1.
case: (ltP 0 (thin s))=> high.
- have [_ _ one] := @aer_inward_thin_support R p r h f rp hp small
    (aer_mean_inner cut) (fun t hi => (aer_mean_outer cut hi).1) s pp high.
  by rewrite one mul1r.
have nil : thin s = 0 by apply/eqP; rewrite eq_le high pos.
by rewrite nil mulr0.
Qed.

(** Source for [aer_inward_cut_loss]: blueprint eq:in:radialfield.
    The radial derivative consumes one inverse power of the
    width of the wider collar. *)
Lemma aer_inward_cut_loss (s : R) :
  0 <= s -> s <= r^+2 -> `|2*s*rate s| * h <= 2*M.
Proof.
move=> sn hi.
have two : 0 <= (2:R) by lra.
have loss := @aer_inward_cut_rate_bound R f df M profile r h s hp.
rewrite normrM (ger0_norm (mulr_ge0 two sn)).
apply: (le_trans (ler_wpM2r (ltW hp)
  (ler_pM (mulr_ge0 two sn) (normr_ge0 _) (ler_wpM2l two hi) loss))).
have eqn : 2*r^+2*(M*((r^+2)^-1/h))*h = 2*M*((r^+2)^-1*r^+2)*(h^-1*h) by ring.
by rewrite eqn (mulVf (lt0r_neq0 (exprn_gt0 2 rp))) (mulVf (lt0r_neq0 hp)) !mulr1.
Qed.

(** Source for [aer_inward_cut_error]: blueprint eq:in:thinmass.
    On the support of the derivative of the wider cutoff the
    bulk weight equals the full weight. The resulting error is
    small even relative to the bulk weight. *)
Theorem aer_inward_cut_error (s J K : R) :
  0 <= s -> 0 <= K ->
  (r^+2 <= 2*s -> h <= depth s -> `|J| <= K*h^+2*((4*h)^+p* phi s)) ->
  `|2*s*rate s*J| <= 2*M*K*4^+p*h^+p.+1*bulk s.
Proof.
move=> sn kn edge.
have cut := aer_inward_profile_cut profile.
have bn := (andP (@aer_inward_split_bounds R p r h f (aer_mean_range cut) s sn).2).1.
have mn := le_trans ler01 (aer_inward_profile_constant profile).
have two : 0 <= (2:R) by lra.
have kn0 := mulr_ge0 (mulr_ge0 (mulr_ge0 two mn) kn) (exprn_ge0 p (ler0n R 4)).
case: (pselect (rate s = 0))=> nz.
- rewrite nz mulr0 mul0r normr0.
  exact (mulr_ge0 (mulr_ge0 kn0 (ltW (exprn_gt0 _ hp))) bn).
have [lo hi eqn] := @aer_inward_cut_transition R f df M profile p r h s hp small nz.
have sr : s <= r^+2.
  have n := le_trans (ltW hp) lo.
  by rewrite /aer_inward_depth subr_ge0 ler_pdivrMr ?exprn_gt0 // mul1r in n.
have loss := aer_inward_cut_loss sn sr.
have le := edge (aer_inward_inner_radius rp small hi) lo.
have eq1 : K*h^+2*((4*h)^+p* phi s) = h*(K*4^+p*h^+p.+1* phi s).
  rewrite exprMn [h^+p.+1]exprS [h^+2]expr2; ring.
rewrite eq1 in le.
rewrite normrM eqn.
have w := (andP (aer_phi_bounds p r sn)).1.
have pos := mulr_ge0 (mulr_ge0 (mulr_ge0 kn (exprn_ge0 p (ler0n R 4)))
  (ltW (exprn_gt0 p.+1 hp))) w.
have loss1 := ler_wpM2r pos loss.
rewrite -(mulrA `|2*s*rate s| h) in loss1.
have match0 : 2*M*(K*4^+p*h^+p.+1* phi s) = 2*M*K*4^+p*h^+p.+1* phi s by ring.
rewrite match0 in loss1.
exact (le_trans (ler_wpM2l (normr_ge0 _) le) loss1).
Qed.

(** Source for [aer_inward_cut_small]: blueprint eq:in:radialfield.
    For the pointwise field estimate one may keep just two
    powers of the larger collar width. *)
Lemma aer_inward_cut_small (s K : R) :
  (0 < p)%N -> 0 <= s -> 0 <= K ->
  K*h^+p.+1*bulk s <= K*h^+2* phi s.
Proof.
move=> pp sn kn.
have cut := aer_inward_profile_cut profile.
have [bn le] := andP (@aer_inward_split_bounds R p r h f (aer_mean_range cut) s sn).2.
have one : h <= 1 by move: small; lra.
have pow : h^+p.+1 <= h^+2.
  have two : (2 <= p.+1)%N by [].
  rewrite -[p.+1](subnK two) exprD.
  exact (ler_piMl (sqr_ge0 h) (exprn_ile1 _ (ltW hp) one)).
exact (ler_pM (mulr_ge0 kn (ltW (exprn_gt0 _ hp))) bn (ler_wpM2l kn pow) le).
Qed.
End InwardCutError.
