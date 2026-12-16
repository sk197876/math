(** OpenAI (2026), Lemma 6.3. The mass of all retraces. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.
From OpenAI2026aer Require Import PackingForest PackingDensities PackingRetrace PackingBins.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PackingRetraceMass.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

Hypothesis forest : aer_packing_forest Q depth.
Variable R : realType.
Local Notation measure := (set X -> \bar R).
Local Notation fstQ := (@aer_packing_first X J Q depth).
Local Notation region A := (\bigcup_(i in A) Q i).
Local Open Scope ereal_scope.

Variables (A : set J) (d : J -> R) (mu vol : measure).
Hypothesis dens : aer_packing_densities Q A d mu vol.
Local Notation drop := (@aer_packing_drop X J Q R A d).
Local Notation retrace := (@aer_packing_retrace X J Q R A d).

(** Source for [aer_packing_retrace_mass]: blueprint
    pk:new-retrace. Group a pair of marked cubes
    according to the density of its outer member.
    For the manuscript take [e] equal to exp 1. *)
Theorem aer_packing_retrace_mass (a e s : R) (N : nat) :
    (0 < a)%R -> (0 < e)%R -> (0 < s)%R ->
    (forall i, A i -> (a <= d i < a* e^+N)%R) ->
    mu (region (retrace s)) <= (N%:R*(e/s))%:E * mu setT.
Proof.
move=> ap ep sp band.
have [mm mv meas mass] := dens.
pose F k := region (drop (a* e^+k)%R (e/s)%R).
have sub : region (retrace s) `<=` \bigcup_(k in [set k : nat | (k < N)%N]) F k.
  move=> x [j [aj [i [ai inside small]]] qj].
  have [k [kn /andP[lo hi]]] := aer_packing_bin (band _ ai).
  exists k=> //; exists j=> //.
  split=> //; last by exists i; split.
  rewrite mulrAC ler_pdivlMr // mulrC.
  exact (le_trans small hi).
apply: le_trans (measure_mono mm sub) _.
have vp := divr_gt0 ep sp.
apply: (@aer_packing_bin_mass X R mu F (e/s)%R N mm (ltW vp))=> k.
exact (@aer_packing_drop_mass X J Q depth forest R A d mu vol dens
  (a* e^+k)%R (e/s)%R (mulr_gt0 ap (exprn_gt0 k ep)) vp).
Qed.
End PackingRetraceMass.
