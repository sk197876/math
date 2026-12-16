(** OpenAI (2026), Lemma 6.2. Choose the band threshold after the exponents. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP.
From OpenAI2026aer Require Import IntegralCauchy FluxWindow FluxAllowance FluxRadius FluxBandPrices FluxPatchTolerance ChargeKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxBandPlan.
Variable R : realType.

Variables (m q : nat) (low top loss C1 Cp t0 tc K L0 : R).
Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation peak := (pow (2* pi) (-(m%:R/2))).
Local Notation beta := (peak* E (-(9/2))).
Local Notation prof := ((5:R)*2^+m).
Local Notation H0 := ((2:R)*64^+m).
Local Notation h := (m%:R*40:R).
Local Notation A := (80*(h+1)).
Local Notation M L := (@aer_flux_window R L).
Local Notation u L := (2*(h+1)* M L).
Local Notation w L := (A* M L).
Local Notation e B L := (L* E (-B)).

(** Source for [aer_flux_band_plan]: blueprint eq:pk:cube-range
    and eq:pk:moment-dilation. The two integer exponents
    are fixed before eps. The lower threshold for B
    can then depend on eps. *)
Theorem aer_flux_band_plan (n j : nat) :
    0 < low -> 0 < t0 -> 0 < tc -> (1 <= n)%N -> (m <= n)%N ->
    forall eps, 0 < eps <= 1 ->
    exists b, 1 < b /\ forall B, b <= B ->
      @aer_flux_band_prices R m q low top loss C1 Cp t0 tc K L0 n j B (pow B eps).
Proof.
move=> rp tp cp n1 mn eps ep.
have hn := mulr_ge0 (ler0n R m) (ler0n R 40).
have [c [one [[c1 c2 c3 c4 c5] [c6 c7 c8 c9 c10]]]] :=
  @aer_flux_band_constants R m q low top C1 Cp K L0.
have [d small] := @aer_flux_patch_tolerance R t0 tc low loss m q tp cp rp.
have a1 := (ltac:(by move: hn; lra) : 1 <= A).
have cd : 1 <= Num.max c d by rewrite le_max one.
have [b [b1 hi]] := @aer_flux_allowance_start R A (Num.max c d)
  n (j+j+10+4+2)%N eps a1 cd ep.
exists b; split=> // B low0.
pose L := pow B eps.
have [size big m1 prod tiny] := hi B low0.
have l1 := le_trans (ler1n R 16) (andP size).1.
have [u2 eqn two cmp _] := @aer_flux_radius_bounds R h (M L) hn m1.
have wn := le_trans (ler0n R 2) two.
have un := le_trans (ler0n R 2) u2.
have uw : u L <= w L by rewrite -eqn; exact (ler_peMl un (ler1n R 40)).
have up : 0 <= u L <= w L by rewrite un uw.
have wp : 0 <= w L <= w L by rewrite wn lexx.
have bound := prod (w L) (Num.max c d) 0%N wp (lexx _) (leq0n _).
rewrite expr0 mulr1 ge_max in bound.
have [cl dl] := andP bound.
have cost y v i (scope : 0 <= y <= w L) (vc : v <= c) (short : (i <= n)%N) :
    v* y^+i <= L.
  by apply: prod=> //; rewrite le_max vc.
have win := cost _ _ _ wp one n1.
rewrite expr1 mul1r in win.
have mn0 := le_trans ler01 m1.
have forty : 0 <= 40* M L <= w L by rewrite (mulr_ge0 (ler0n R 40) mn0) cmp.
constructor=> //.
- by rewrite two win.
- exact (cost _ _ _ wp c6 (leqnn _)).
- exact (conj (cost _ _ _ forty c7 mn) (le_trans c5 cl)).
- split; first exact (le_trans c3 cl).
  have pos := mulr_gt0 rp (@aer_charge_normalisation R m).
  have step := le_trans c4 cl.
  by rewrite -[L* low* peak]mulrA -ler_pdivrMr // mul1r.
- exact (conj (le_trans c1 cl) (le_trans c2 cl)).
- exact (cost _ _ _ up c8 mn).
- by have lo := cost _ _ _ up c9 n1; have top0 := cost _ _ _ up c10 n1;
     rewrite !expr1 in lo top0.
move=> a ab.
have small0 := tiny a ab.
split=> //; apply: (small L _ l1 dl).
have step : (2 <= j+j+10+4+2)%N by rewrite addnC leq_addr.
exact (@aer_flux_patch_small R L (E (-a)) (j+j+10+4+2)%N
  l1 step (ltW (real_exponential_positive laws _)) small0).
Qed.
End FluxBandPlan.
