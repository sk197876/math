(** OpenAI (2026), Lemma 6.3. Packing in a dyadic forest. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.
From OpenAI2026aer Require Import PackingForest PackingDensities PackingGeneration PackingPayment PackingTerminal PackingRetraceMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PackingDyadic.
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
Local Notation final := (@aer_packing_terminal X J Q R A d).

(** Source for [aer_lemma_6_3]: OpenAI (2026), Lemma 6.3,
    blueprint pk:packing, eq:pk:pack:conclusion.
    Use N geometric intervals to cover the densities.
    The chain length is n plus one. The argument works
    for any base e with the indicated covering property.
    The measure is restricted to the union of the roots. *)
Theorem aer_lemma_6_3 (a e L S s z : R) (n N : nat) :
    (0 < a)%R -> (0 < e)%R -> (0 < s)%R ->
    (0 < L)%R -> (L* s <= S)%R -> (0 < z < 1)%R ->
    (forall i, A i -> (a <= d i < a* e^+N)%R) ->
    @aer_packing_payment X J Q R A d L mu z ->
    mu (region (final S n)) <=
      ((1-z)^+n+N%:R*(e/s))%:E * mu setT.
Proof.
move=> ap ep sp lp gap /andP[zp z1] band pay.
have [mm mv meas mass] := dens.
have mq i (ai : A i) := (meas i ai).1.
have pos i (ai : A i) := le_trans (ltW ap) (andP (band _ ai)).1.
have cp : (0 < 1-z)%R by rewrite subr_gt0.
have cover := @aer_packing_terminal_cover X J Q depth R A d L S s n lp gap pos.
have price i (ai : A i) := @aer_packing_payment_bound X J Q R A d L mu z mm mq pay i ai.
have survive := @aer_packing_survival X J Q depth forest R A d L mu (1-z)%R
  mm cp mq (ltac:(move=> i ai; have [w [_ _ value]] := mass i ai;
    exact (price i ai _ value))) n.
have bad := @aer_packing_retrace_mass X J Q depth forest R A d mu vol dens
  a e s N ap ep sp band.
apply: le_trans (measure_binary_cover mm cover) _.
have gn : 0 <= ((1-z)^+n)%:E by rewrite lee_fin; exact (exprn_ge0 n (ltW cp)).
have bn : 0 <= (N%:R*(e/s))%:E.
  by rewrite lee_fin; exact (mulr_ge0 (ler0n R N) (ltW (divr_gt0 ep sp))).
by rewrite EFinD (@ge0_muleDl R (mu setT) _ _ gn bn); exact (leeD survive bad).
Qed.
End PackingDyadic.
