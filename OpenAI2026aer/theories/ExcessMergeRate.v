(** OpenAI (2026), Lemma 5.5. Growth of the merger coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower RealPowerNaturalHausdorff.
From OpenAI2026aer Require Import SignedExcessRates RateComparison SeparationScale SeparationGrowth BandRoom BandFloor BandSpacing BandChoice
  ExcessBarrier ExcessMerger.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessMergeRate.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation X := (@aer_iterated_exp R).
Local Notation Y := (@aer_iterated_log R).
Local Notation F := (@aer_signed_rate R).
Local Notation b := (@aer_separation_scale R).



Variables (C d : R).
Local Notation next := (@aer_excess_merge_coefficient R).

(** Source for [aer_excess_merge_rate]: blueprint eq:ex:merge-k
    and eq:ex:band-spacing. The fixed term in the next
    exponent pays for the constant in the comparison
    of the two moments. *)
Theorem aer_excess_merge_rate (x h u S : R) :
    0 <= C -> 0 <= d -> 1 <= x -> 3*C+2*d <= h ->
    0 <= u <= E (h*x) -> 0 <= S <= E (d*x) ->
    next u S C <= E ((4*h)*x).
Proof.
move=> cn dn x1 large /andP[un cap] /andP[sn high].
have hn : 0 <= h by lra.
have hp := mulr_ge0 hn (le_trans ler01 x1).
have dp := mulr_ge0 dn (le_trans ler01 x1).
have p := real_exponential_positive laws.
have cost : 1+3*C <= E ((h-2*d)*x).
  apply: (le_trans (real_exponential_tangent laws (3*C))).
  rewrite real_exponential_order.
  have le := ler_peMr (ltac:(by lra) : 0 <= h-2*d) x1.
  lra.
pose r := 2*(d*x)+3*(h*x).
have less : u <= E r.
  apply: (le_trans cap); rewrite real_exponential_order /r; lra.
have part : S^+2*u^+3 <= E r.
  rewrite /r (real_exponential_add laws).
  have first := lerXn2r 2 sn (ltW (p _)) high.
  have last := lerXn2r 3 un (ltW (p _)) cap.
  apply: (le_trans (ler_pM (sqr_ge0 S) (exprn_ge0 3 un) first last)).
  by rewrite -!real_exponential_natural_multiple.
have join : 4*h*x = (h-2*d)*x+r by rewrite /r; ring.
rewrite join (real_exponential_add laws).
apply: (le_trans _ (ler_wpM2r (ltW (p _)) cost)).
rewrite mulrDl mul1r /aer_excess_merge_coefficient -[3*C*S^+2*u^+3]mulrA.
exact (lerD less (ler_wpM2l (mulr_ge0 (ler0n R 3) cn) part)).
Qed.

Variables (Q : nat) (a0 : R).
Hypotheses (ap : 0 < a0) (ln : 1 <= L a0) (high : X (Q * 2)%N 0 <= (L a0)^+3).

(** Source for [aer_excess_scale_order]: blueprint ex:new-band-spacing.
    All uses of the separation function are above the
    lower endpoint of the range of its inverse. *)
Theorem aer_excess_scale_order u v :
    a0 <= u -> u <= v -> 1 <= b Q u /\ b Q u <= b Q v.
Proof.
move=> au uv.
have up := lt_le_trans ap au.
have le : L a0 <= L u by rewrite real_logarithm_order.
have lu := le_trans ln le.
have hh := le_trans high (lerXn2r 3 (le_trans ler01 ln) (le_trans ler01 lu) le).
have [lo _ _] := @aer_separation_lower R Q u lu hh.
split; first exact (le_trans (exprn_ege1 201 lu) lo).
exact (@aer_separation_monotone R Q u v up lu hh uv).
Qed.
End ExcessMergeRate.
