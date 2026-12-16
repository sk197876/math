(** OpenAI (2026), Lemma 7.2. Comparison of the three disk radii. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureChargeLengths.
Variable R : realType.

Local Notation delta := ((1:R)/4096).

(** Source for [aer_failure_charge_lengths]: blueprint
    eq:ce:physicalparameters. Both of the smaller disks
    lie strictly inside the corresponding open disks. *)
Lemma aer_failure_charge_lengths (x : R) :
    0 < x -> [ /\ 0 < (1:R)/4 <= 1/4, x/8 < (1/4)* x,
      0 < delta <= 1/2, 0 < delta/256 <= 1/4 & delta* x/384 < delta/256* x ].
Proof.
move=> xp; split; try apply/andP; try split; lra.
Qed.

(** Source for [aer_failure_charge_half]: blueprint ce:failed,
    eq:ce:physicalparameters. Bound the radius in Lemma 2.5. *)
Lemma aer_failure_charge_half (x a : R) :
    0 < x -> a <= 1/4 -> a <= 1 /\ a* x <= x/2.
Proof.
move=> xp top; have := ler_wpM2r (ltW xp) top.
by split; lra.
Qed.
End FailureChargeLengths.
