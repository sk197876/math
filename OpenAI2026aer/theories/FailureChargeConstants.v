(** OpenAI (2026), Lemma 7.2. Choice of constants for the two energy estimates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  RealMetricBackground MetricClosedBalls HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP BorelRegularMeasureUP TopologicalBorel MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic RealSubsetIntegralGraph RestrictedIntegralIdentity
  ExtendedRealOrderTopology MeasureSubsetIntegral BorelFunctionUP FiniteDominatedNonnegativeIntegral.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities RealNormUP HilbertFormCompactness MetricClosedBalls
  EuclideanHausdorffLebesgue EuclideanClosedBallVolume EuclideanBallVolume.
From OpenAI2026aer Require Import InwardCutCost.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureChargeConstants.
Variables (R : realType) (m Q : nat).
Variables (k A B M : R).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation vol := ((Q%:R+1)* omega*2^+m).
Local Notation cut := (aer_inward_cut_cost m%:R k 0 (16* M)).
Local Notation block := ((2:R)^+m).
Local Notation loss := (block*(1+block* k^+2)+A*((8+4* Q%:R)* B)).

(** Source for [aer_failure_charge_cost]: blueprint ce:failed,
    eq:ce:limits. This is the cost of the cut-off on the
    fourfold enlargement, with the volume factor removed. *)
Definition aer_failure_charge_cost (a : R) :=
  cut*(vol*8^+m)/(8* a)^+2.

(** Source for [aer_failure_charge_coefficient]: blueprint
    ce:failed and eq:lt:weighted-scalar. The same coefficient
    controls both excess and tilt on the half disk. *)
Definition aer_failure_charge_coefficient (a : R) :=
  (1+loss)* aer_failure_charge_cost a.

(** Source for [aer_failure_charge_price]: blueprint ce:failed.
    This is the constant in the mean value estimate used to
    control the smaller of the two heights. *)
Definition aer_failure_charge_price (r : R) :=
  2*(1+vol*2^+m)/(omega*(r/8)^+m).

(** Source for [aer_failure_charge_positive]: blueprint
    ce:failed. The constants are independent of the graph. *)
Lemma aer_failure_charge_positive (a r : R) :
    0 <= A -> 0 <= B -> 0 < r ->
    [ /\ 0 <= aer_failure_charge_cost a, 0 <= aer_failure_charge_coefficient a &
      0 < aer_failure_charge_price r ].
Proof.
move=> an bn rp.
have op := (euclidean_unit_ball_volumeE R m).2.
have nn := exprn_ge0 m (ler0n R 2).
have vn := mulr_ge0 (mulr_ge0 (addr_ge0 (ler0n R Q) ler01) (ltW op)) nn.
have cn := @aer_inward_cut_positive R m%:R k 0 (16* M) (ler0n R m).
have cp : 0 <= aer_failure_charge_cost a := divr_ge0 (mulr_ge0 cn
  (mulr_ge0 vn (exprn_ge0 m (ler0n R 8)))) (sqr_ge0 _).
have fee := mulr_ge0 nn (addr_ge0 ler01 (mulr_ge0 nn (sqr_ge0 k))).
have ln : 0 <= loss := addr_ge0 fee (mulr_ge0 an (mulr_ge0
  (addr_ge0 (ler0n R 8) (mulr_ge0 (ler0n R 4) (ler0n R Q))) bn)).
split; first exact cp.
- exact (mulr_ge0 (addr_ge0 ler01 ln) cp).
have one : 0 < 1+vol*2^+m by have := mulr_ge0 vn nn; lra.
exact (divr_gt0 (mulr_gt0 (ltr0n R 2) one)
  (mulr_gt0 op (exprn_gt0 m (divr_gt0 rp (ltr0n R 8))))).
Qed.
End FailureChargeConstants.
