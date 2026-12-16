(** OpenAI (2026), Lemma 6.3. Decreases of the density. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.
From OpenAI2026aer Require Import PackingForest PackingDensities.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PackingRetrace.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

Hypothesis forest : aer_packing_forest Q depth.
Variable R : realType.
Local Notation measure := (set X -> \bar R).
Local Notation fstQ := (@aer_packing_first X J Q depth).
Local Notation region A := (\bigcup_(i in A) Q i).
Local Open Scope ereal_scope.

Variables (A : set J) (d : J -> R).

(** Source for [aer_packing_retrace]: blueprint pk:new-retrace.
    A decrease between two marked ancestors affects the
    whole inner cube. *)
Definition aer_packing_retrace (s : R) :=
  [set j | A j /\ exists i, [ /\ A i, Q j `<=` Q i & (s* d j <= d i)%R ]].

(** Source for [aer_packing_drop]: blueprint pk:new-retrace.
    The two thresholds specify a class of retraces. *)
Definition aer_packing_drop (u v : R) :=
  [set j | [ /\ A j, (d j <= v* u)%R &
    exists i, [ /\ A i, Q j `<=` Q i & (u <= d i)%R ] ]].

Variables (mu vol : measure).
Hypothesis dens : aer_packing_densities Q A d mu vol.

(** Source for [aer_packing_drop_mass]: blueprint pk:new-retrace.
    Take first cubes twice, at the high threshold for
    the ancestors and at the low threshold for their
    marked descendants. *)
Theorem aer_packing_drop_mass (u v : R) :
    (0 < u)%R -> (0 < v)%R ->
    mu (region (aer_packing_drop u v)) <= v%:E * mu setT.
Proof.
move=> up vp.
pose low := aer_packing_drop u v.
pose high := [set i | A i /\ (u <= d i)%R].
have [mm mv _ _] := dens.
have sub : region low `<=` region high.
  move=> x [j [_ _ [i [ai inside hi]]] qj].
  by exists i; [split|exact (inside x qj)].
have left := @aer_packing_light X J Q depth forest R A d mu vol dens
  (v* u)%R low (mulr_gt0 vp up) (ltac:(by move=> i [ai _ _]))
  (ltac:(by move=> i [_ le _])).
have right := @aer_packing_heavy X J Q depth forest R A d mu vol dens
  u high up (fun i hi => hi.1) (fun i hi => hi.2).
have un : 0 <= (u^-1)%:E by rewrite lee_fin invr_ge0; exact (ltW up).
have pos : 0 <= (v* u)%:E by rewrite lee_fin; exact (ltW (mulr_gt0 vp up)).
have whole := @measure_mono R X mu mm (region high) setT (ltac:(by move=> x _)).
have bound := le_trans (measure_mono mv sub) (le_trans right (lee_wpmul2l un whole)).
apply: le_trans (le_trans left (lee_wpmul2l pos bound)) _.
by rewrite muleA -EFinM -mulrA mulfV ?gt_eqF // mulr1.
Qed.
End PackingRetrace.
