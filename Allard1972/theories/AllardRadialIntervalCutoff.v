(** Allard (1972), proof of 5.1(1), p. 445.
    Continuous interval cutoffs approach the
    half-open convention pointwise. The cutoff is
    zero at the lower endpoint and eventually
    equals one at the upper endpoint. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra.
From Federer Require Import RealMetricBackground CumulativeIntegrationByParts
  CompactSupportFunctionUP StieltjesDaniellIntegral IntervalBumpFunctions.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialIntervalCutoff.
Variable R : realType.
Local Notation S := (real_line_metric R).
Variables a b : R.
Local Notation clip x := (Num.min 1 (Num.max 0 x)).
Local Notation scale i := ((i.+1)%:R : R).
Local Notation left i t := (clip (scale i*(t-a))).
Local Notation right i t := (clip (1+scale i*(b-t))).

Definition allard_radial_interval_cutoff (i : nat) (t : S) : R :=
  left i t * right i t.

Theorem allard_radial_interval_cutoff_laws :
  [ /\ (forall i, compactly_supported_continuous_functions (allard_radial_interval_cutoff i)),
    (forall i t, 0 <= allard_radial_interval_cutoff i t <= 1),
    (forall i t, ~ (t \in (`[a,b+1])%R) -> allard_radial_interval_cutoff i t = 0) &
    forall t : S, exists j, forall i, (j <= i)%N ->
      allard_radial_interval_cutoff i t = right_half_open_integrand a b (fun _ => 1) t ].
Proof.
have clip_range (x : R) : 0 <= clip x <= 1.
  apply/andP; split.
  - by rewrite le_min ler01 le_max lexx.
  - by rewrite ge_min lexx.
have clip_zero (x : R) : x <= 0 -> clip x = 0.
  by move=> h; rewrite (max_l h) (min_r ler01).
have clip_one (x : R) : 1 <= x -> clip x = 1.
  move=> hx; rewrite (max_r (le_trans ler01 hx)) (min_l hx); reflexivity.
have hScale i : 0 < scale i by rewrite ltr0n.
have half_open_zero i t : t <= a -> allard_radial_interval_cutoff i t = 0.
  move=> h; rewrite /allard_radial_interval_cutoff clip_zero ?mul0r //.
  apply: mulr_ge0_le0; first exact: ltW (hScale i).
  by rewrite subr_le0.
have one_past b0 (positive_b0 : 0 < b0) :
    exists j, forall i, (j <= i)%N -> 1 <= scale i*b0.
  exists (Num.bound b0^-1)=> i bound_i.
  have inv_nonnegative : 0 <= b0^-1 by rewrite invr_ge0 ltW.
  have bound := @archi_boundP R _ inv_nonnegative.
  have step_bound : (Num.bound b0^-1)%:R <= scale i.
    by rewrite ler_nat; exact: leq_trans bound_i (leqnSn i).
  rewrite -(@ler_pdivrMr R b0 (scale i) 1 positive_b0) mul1r.
  exact: le_trans (ltW bound) step_bound.
have cutoff_off i t : ~ (t \in (`[a,b+1])%R) -> allard_radial_interval_cutoff i t = 0.
  move=> outside; case: (lerP t a)=> h; first exact: half_open_zero.
  have t_large : b+1 < t.
    rewrite ltNge; apply/negP=> last; apply: outside.
    by rewrite in_itv /= (ltW h) last.
  have scale1 : 1 <= scale i by rewrite ler1n.
  have b_t : b-t <= -1 by lra.
  have product_negative : scale i * (b-t) <= -1.
    apply: le_trans (ler_wpM2l (ltW (hScale i)) b_t) _.
    by rewrite mulrN1 lerNl opprK.
  have zero_right : 1+scale i*(b-t) <= 0 by lra.
  by rewrite /allard_radial_interval_cutoff (clip_zero _ zero_right) mulr0.
split.
- move=> i; split.
  + move=> t.
    have hclip (g : S -> S) x : continuous g -> (fun y : S => (clip (g y) : S)) @ x --> (clip (g x) : S).
      move=> continuous_g; apply: (@continuous_min R S (fun _ => 1) (fun u => Num.max 0 (g u)) x).
      - exact: cvg_cst.
      - apply: (@continuous_max R S (fun _ => (0 : R^o)) (fun y : S => (g y : R^o)) x).
        + exact: cvg_cst.
        + exact: (@continuous_g x).
    have left_c : continuous (fun u : S => (scale i*(u-a) : S)).
      move=> u; apply: (@continuousM R S (fun _ => scale i) (fun u => u-a) u).
      - exact: cvg_cst.
      - apply: (@continuousB R R^o S (fun v => v) (fun _ => a) u).
        + exact: cvg_id.
        + exact: cvg_cst.
    have right_c : continuous (fun u : S => (1+scale i*(b-u) : S)).
      move=> u.
      apply: (@continuousD R R^o S (fun _ => 1) (fun u => scale i*(b-u)) u).
      - exact: cvg_cst.
      - apply: (@continuousM R S (fun _ => scale i) (fun u => b-u) u); first exact: cvg_cst.
        apply: (@continuousB R R^o S (fun _ => b) (fun v => v) u).
        + exact: cvg_cst.
        + exact: cvg_id.
    exact: (@continuousM R S _ _ t (hclip _ t left_c) (hclip _ t right_c)).
  + apply: (@real_function_compact_support_in_closed_set R S _
      [set t : S | (a <= t) && (t <= b+1)]).
    * exact: segment_compact.
    * exact: segment_closed_real.
    * by move=> t outside; apply: cutoff_off; rewrite in_itv.
- move=> i t; rewrite /allard_radial_interval_cutoff.
  have /andP [l0 l1] := clip_range (scale i*(t-a)).
  have /andP [r0 r1] := clip_range (1+scale i*(b-t)).
  by apply/andP; split; [exact: mulr_ge0 l0 r0 | rewrite -[leRHS]mul1r; exact: ler_pM l0 r0 l1 r1].
- exact: cutoff_off.
- move=> t; rewrite /right_half_open_integrand; case: ifP=> inside.
  + have /andP [a_t t_b] := inside.
    have positive_delta : 0 < t-a by rewrite subr_gt0.
    have [j eventually] := one_past _ positive_delta.
    exists j=> i ji.
    rewrite /allard_radial_interval_cutoff (clip_one _ (eventually i ji)) mul1r.
    apply: clip_one; rewrite lerDl.
    apply: mulr_ge0; first exact: ltW (hScale i).
    by rewrite subr_ge0.
  + case: (lerP t a)=> t_a.
    * by exists 0%N=> i _; exact: half_open_zero.
    have b_t : b < t.
      rewrite ltNge; apply/negP=> t_b.
      by move: inside; rewrite t_a t_b.
    have positive_delta : 0 < t-b by rewrite subr_gt0.
    have [j eventually] := one_past _ positive_delta.
    exists j=> i ji.
    have negative_right : 1+scale i*(b-t) <= 0.
      rewrite -[b-t]opprB mulrN.
      have h := eventually i ji.
      lra.
    by rewrite /allard_radial_interval_cutoff (clip_zero _ negative_right) mulr0.
Qed.

End RadialIntervalCutoff.
