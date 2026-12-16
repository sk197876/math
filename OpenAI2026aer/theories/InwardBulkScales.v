(** OpenAI (2026), Lemma 8.1. The constants for the family of covering cells. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUniqueness MeasureSubsetIntegral.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerHalfNatural RealPowerExponentOrder
  RealExponentialUP RealExponentialSealed RealExponentialLaws GeometricPowerBounds.
From OpenAI2026aer Require Import MassExcess MassLinear RadialKernel RadialWeights
  InwardCollarDepth InwardMesh InwardScales InwardSmallness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardBulkScales.
Variables (R : realType) (m q : nat).
Local Notation pow := (@real_power R).
Local Notation h := (@aer_inward_sigma R).
Local Notation sig d := (pow d (1/4)).
Local Notation err d := (pow d (3/2)).
Variables (L X : R).
Local Notation l r d := (aer_inward_mesh r (h d) L).
Variables (k k1 c : R).
Local Notation e := (aer_inward_charge_size L X).


(** Source for [aer_inward_bulk_width]: blueprint eq:in:localdensity
    and eq:in:bulksigned. Keep one constant for the bound on
    density and the bound on physical size. *)
Definition aer_inward_bulk_width := Num.max 2 ((1+c)*(X*(4*L)^+2)).

(** Source for [aer_inward_bulk_constant]: blueprint eq:in:bulkvariation
    and eq:in:bulksigned. Here G normalises the weights on the
    cells and H bounds the cost of the enlarged covering. *)
Definition aer_inward_bulk_constant (p : nat) (G H C : R) :=
  Num.max 1 (Num.max (2^+p*c*H) (Num.max (2*G*8^+m) (Num.max (2*G*(1+c)*H) C))).

(** Source for [aer_inward_bulk_costs]: blueprint eq:in:bulkvariation
    and eq:in:bulksigned. A larger constant may be used for
    the simultaneous estimate on the thin collar. *)
Lemma aer_inward_bulk_costs (p : nat) (G H C C1 : R) :
  aer_inward_bulk_constant p G H C <= C1 ->
  [ /\ 1 <= C1, 2^+p*c*H <= C1, 2*G*8^+m <= C1,
    2*G*(1+c)*H <= C1 & C <= C1 ].
Proof.
rewrite /aer_inward_bulk_constant !ge_max.
by move=> /andP[a /andP[b /andP[d /andP[g h]]]].
Qed.

Local Notation B := aer_inward_bulk_width.
Variables (A H T F t0 volume eta : R).

(** Source for [aer_inward_bulk_scales]: blueprint eq:in:localscalar
    and eq:in:bulksigned. The choice of the threshold is uniform
    in the radius, the covering and the level of Theorem 3.1. *)
Definition aer_inward_bulk_scales (d r : R) :=
  [ /\ 0 < h d, 8*h d <= 1, d*r <= l r d, d <= eta &
    [ /\ 4*k*(d*r) <= 1, 2*k1*(d*r) < 1, (1+c)*e d <= B*err d,
      l r d+d*r <= B*sig d &
      [ /\ 0 <= e d <= t0, 2*(5^+m*(A*(2*(H*e d)))) < volume &
        F*T*8^+m*e d*(1+q%:R) <= 1/4 ] ] ].

(** Source for [aer_inward_bulk_threshold]: blueprint eq:in:localscalar
    and eq:in:bulksigned. In addition to the two smallness
    conditions on the cells, impose the original and the new
    curvature restrictions. *)
Theorem aer_inward_bulk_threshold :
  1 <= L -> 0 <= X -> 0 < k1 -> k <= k1 -> 0 < t0 -> 0 < volume -> 0 < eta ->
  exists a, 0 < a /\ forall d r, 0 < d <= a -> d <= 1 -> 0 < r <= 1 ->
    aer_inward_bulk_scales d r.
Proof.
move=> large xn kp kk tp vp ep.
have [a [ap count]] := @aer_inward_count_threshold R m q L X A H T F t0 volume xn tp vp.
have [b [bp scale]] := @aer_inward_physical_scales R L large.
have kn : 0 < 1+4*k1 by lra.
exists (Num.min a (Num.min b (Num.min eta (1/(1+4*k1))))).
split; first by rewrite !lt_min ap bp ep divr_gt0.
move=> d r /andP[dp small] d1 r0.
rewrite !le_min in small; move/andP: small=> [da /andP[db /andP[de thin]]].
have b2 : 2 <= B by rewrite /aer_inward_bulk_width le_max lexx.
have [hp close high phys] := scale _ _ B (andb_true_intro (conj dp db)) d1 r0 b2.
have sel := count _ (andb_true_intro (conj dp da)) d1.
have size : (1+c)*e d <= B*err d.
  rewrite /aer_inward_charge_size mulrA.
  apply: (ler_wpM2r (real_power_nonnegative _ _)).
  by rewrite /aer_inward_bulk_width le_max lexx orbT.
have /andP[rp r1] := r0.
have dr := mulr_gt0 dp rp.
have close0 := ler_piMr (ltW dp) r1.
have low : 4*k1*(d*r) < 1.
  rewrite ler_pdivlMr // mulrDr mulr1 [d*(_*k1)]mulrC in thin.
  have le := ler_wpM2l (ltW (mulr_gt0 (ltr0n R 4) kp)) close0.
  have strict : 4*k1*d < d+4*k1*d by rewrite ltrDr.
  exact (le_lt_trans le (lt_le_trans strict thin)).
have thin0 := ler_wpM2r (ltW dr) (ler_wpM2l (ler0n R 4) kk).
have thin1 := ler_wpM2r (ltW dr)
  (ler_wpM2r (ltW kp) (ltac:(by lra) : (2:R) <= 4)).
split=> //; split=> //.
- exact (le_trans thin0 (ltW low)).
exact (le_lt_trans thin1 low).
Qed.
End InwardBulkScales.
