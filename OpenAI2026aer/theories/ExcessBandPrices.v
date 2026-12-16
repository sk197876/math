(** OpenAI (2026), Section 5. Bounds on the transition scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower RealPowerNaturalHausdorff.
From OpenAI2026aer Require Import SignedExcessRates RateComparison SeparationScale SeparationGrowth BandRoom BandFloor BandSpacing BandChoice
  ExcessBarrier ExcessMerger ExcessMergeRate GridLevels ExcessBandCap ExcessInitialComparison ExcessInitialCoefficient
  ExcessAdjusted ExcessTimeCosts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessBandPrices.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation X := (@aer_iterated_exp R).
Local Notation Y := (@aer_iterated_log R).
Local Notation F := (@aer_signed_rate R).
Local Notation b := (@aer_separation_scale R).





Variables (Q : nat) (T : R).
Local Notation x := (F Q.+1 T).
Local Notation a0 := (x^+2).
Local Notation adj := (@aer_excess_adjusted R).
Local Notation b0 := (b Q (adj a0)).
Local Notation B0 := (@aer_excess_initial_base R Q T).
Local Notation R0 := (if (1 < Q.+1)%N then E (6*b0) else 0).
Local Notation pow := (@real_power R).
Hypotheses (tp : 0 < T) (lt0 : L T <= x/2) (large : 256 <= x)
  (ln : 1 <= L x) (hi : X (Q * 2)%N 0 <= (L x)^+3).

(** Source for [aer_excess_separation_scales]: blueprint
    eq:ex:transition and eq:ex:band-spacing. The first
    argument is the adjusted level. The second may be
    twice the largest level of the current band. *)
Lemma aer_excess_separation_scales a A :
    a0 <= a <= T -> a <= A ->
    [ /\ 1 <= b Q A, L a <= b Q A, 0 <= b Q (adj a) & b Q (adj a) <= b Q A ].
Proof.
move=> /andP[lo top] aA.
have xp := lt_le_trans (ltr0n R 256) large.
have [first /andP[_ cap] low _ _] :=
  @aer_excess_adjusted_room R T x a tp lt0 large lo top.
have cmp := @aer_excess_scale_order R Q x xp ln hi.
have [start end0] := cmp _ A low (le_trans cap aA).
have [_ second] := cmp _ A first aA.
have ap := lt_le_trans xp first.
have small : L x <= L a by rewrite real_logarithm_order.
have one := le_trans ln small.
have high := le_trans hi (lerXn2r 3 (le_trans ler01 ln) (le_trans ler01 one) small).
have [price _ _] := @aer_separation_lower R Q a one high.
split=> //.
- exact (le_trans start end0).
- apply: (le_trans _ (le_trans price second)); rewrite -[leLHS]expr1.
  exact (ler_weXn2l one (isT : (1 <= 201)%N)).
exact (le_trans ler01 start).
Qed.

(** Source for [aer_excess_first_scales]: blueprint ex:initialization.
    The price for a split is exactly zero at multiplicity
    one. The polynomial price of the first band suffices
    in that case as well. *)
Theorem aer_excess_first_scales :
    a0 <= T ->
    [ /\ 1 <= L a0, X (Q * 2)%N 0 <= (L a0)^+3, x <= B0,
      0 <= R0 <= B0^+6 & (1 < Q.+1)%N -> E b0 <= B0 ].
Proof.
move=> top.
have xp := lt_le_trans (ltr0n R 256) large.
have x1 := le_trans (ler1n R 256) large.
have xn := ltW xp.
have xa : x <= a0 by rewrite expr2; exact (ler_peMr xn x1).
have le : L x <= L a0 by rewrite real_logarithm_order ?exprn_gt0.
have l1 := le_trans ln le.
have high := le_trans hi (lerXn2r 3 (le_trans ler01 ln) (le_trans ler01 l1) le).
have base := @aer_excess_initial_base_lower R Q T x1 l1 high.
have [_ _ _ bb] := @aer_excess_separation_scales a0 a0 (introT andP (conj (lexx _) top)) (lexx _).
have pos := lt_le_trans xp base.
have shift (many : (1 < Q.+1)%N) : E b0 <= B0.
  have next : (0 < Q)%N := many.
  by rewrite /aer_excess_initial_base next real_exponential_order.
split=> //.
case: ifP=> many; last by rewrite lexx (exprn_ge0 _ (ltW pos)).
rewrite real_exponential_natural_multiple.
have pp := ltW (real_exponential_positive laws b0).
by rewrite (exprn_ge0 6 pp) (lerXn2r 6 pp (ltW pos) (shift many)).
Qed.

Variables (k : nat) (C L0 A : R) (B : nat -> R) (eps : R).
Local Notation N := (k+k).+1.
Local Notation M := (B0^+k).
Local Notation p := (@aer_excess_band_cap R Q T N%:R N B 0).
Local Notation D := (8*L0*8*(8*C)^+2).
Local Notation c := (4^+Q*N%:R : R).
Hypotheses (bands : @aer_band_spacing R Q T c (eps/2) B)
  (single : Q.+1 = 1%N -> x^+N <= pow (B 0%N) eps)
  (ep : 0 < eps <= 1).

(** Source for [aer_excess_band_room]: blueprint eq:ex:band-spacing. *)
Lemma aer_excess_band_room i :
    (i <= Q)%N -> a0 <= B i <= T /\ 1 < B i /\ pow (B i) eps <= T.
Proof.
move=> iq.
have [first _ last levels _] := bands.
have order0 := @aer_grid_level_order R B Q levels 0%N i (leq0n _) iq.
have order1 := @aer_grid_level_order R B Q levels i Q iq (leqnn _).
have large0 := le_trans (ler1n R 256) large.
have lo := exprn_ege1 2 large0.
have size0 : 1 < B i by lra.
have top : B i <= T by lra.
split; first by apply/andP; split=> //; lra.
exact (conj size0 (le_trans (aer_excess_band_power size0 (andP ep).2) top)).
Qed.

(** Source for [aer_excess_band_space]: blueprint eq:ex:merge-k. *)
Lemma aer_excess_band_space i d h :
    a0 <= T -> 0 <= d -> 4*h <= d -> (i <= Q)%N -> 4*h < E (d*b Q (2*B i)).
Proof.
move=> top dn bound iq.
have [/andP[lo _] [room _]] := @aer_excess_band_room i iq.
have step : a0 <= 2*B i by lra.
have [b1 _ _ _] := @aer_excess_separation_scales a0 (2*B i)
  (introT andP (conj (lexx _) top)) step.
apply: (lt_le_trans _ (real_exponential_tangent laws _)).
by have := ler_peMr dn b1; lra.
Qed.

(** Source for [aer_excess_first_allowance]: blueprint
    ex:initialization and eq:ex:band-spacing.
    Use the bound on the reciprocal coefficient also
    for the moment and the cost of the split. *)
Theorem aer_excess_first_allowance :
    a0 <= T -> A <= x -> 1+D <= x ->
    [ /\ 1 <= M, A <= p, 1+2*(M+1) <= p,
      1+@aer_excess_initial_allowance R C M L0 <= p &
      M <= T /\ ((1 < Q.+1)%N -> E b0 <= T) ].
Proof.
move=> top ax big.
have [l1 _ base _ short] := aer_excess_first_scales top.
have largo := le_trans (ltac:(by rewrite ler_nat) : (5:R) <= 256) (le_trans large base).
have [m1 ap mp le price] := @aer_excess_initial_coefficient R Q T k C L0 A B
  largo (le_trans ax base) (le_trans big base).
have xp := lt_le_trans (ltr0n R 256) large.
have cap := @aer_excess_band_allowance R Q T N%:R N B eps (andP ep).1 (ler0n R N)
  (exprn_gt0 2 xp) l1 bands single 0%N (leq0n _).
have [_ [_ end0]] := @aer_excess_band_room 0%N (leq0n Q).
have pt := le_trans cap end0.
split=> //; split; first exact (le_trans le pt).
move=> many; apply: (le_trans (short many)); apply: (le_trans _ pt).
have norm : 1 <= B0 := le_trans (ler1n R 5) largo.
rewrite /aer_excess_initial_base /aer_excess_band_cap expr0 mul1r.
change (is_true ((if (0 < Q)%N then E (b Q a0) else x) <=
  (if (0 < Q)%N then E (N%:R*b Q a0) else x^+N))).
have qp : (0 < Q)%N := many.
rewrite qp real_exponential_natural_multiple.
rewrite /aer_excess_initial_base qp in norm.
rewrite -[leLHS]expr1.
exact (ler_weXn2l norm (ltn0Sn _)).
Qed.
End ExcessBandPrices.
