(** OpenAI (2026), Lemma 6.3. The two density comparisons. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.
From OpenAI2026aer Require Import PackingForest PackingUnion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PackingDensities.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

Hypothesis forest : aer_packing_forest Q depth.
Variable R : realType.
Local Notation measure := (set X -> \bar R).
Local Notation fstQ := (@aer_packing_first X J Q depth).
Local Notation region A := (\bigcup_(i in A) Q i).
Local Open Scope ereal_scope.

Variables (A : set J) (d : J -> R) (mu vol : measure).
(** Source for [aer_packing_densities]: blueprint pk:packing,
    definition of the densities. The volumes are coordinate
    volumes and need be finite only on marked cubes. *)
Record aer_packing_densities : Prop := {
  aer_packing_mass : is_measure mu;
  aer_packing_volume : is_measure vol;
  aer_packing_measurable : forall i, A i ->
    measure_measurable mu (Q i) /\ measure_measurable vol (Q i);
  aer_packing_identity : forall i, A i -> exists w : R,
    [ /\ (0 < w)%R, vol (Q i) = w%:E & mu (Q i) = (d i* w)%:E ]
}.

Hypothesis dens : aer_packing_densities.

(** Source for [aer_packing_light]: blueprint pk:new-retrace.
    Compare mass with volume on the union of the low cubes. *)
Theorem aer_packing_light (a : R) (B : set J) :
    (0 < a)%R -> B `<=` A -> (forall i, B i -> (d i <= a)%R) ->
    mu (region B) <= a%:E * vol (region B).
Proof.
move=> ap sub upper.
have [mm mv meas eqn] := dens.
apply: (@aer_packing_union X J Q depth forest R mu vol a B mm mv ap
  (fun i bi => (meas i (sub i bi)).2))=> i bi.
have [w [wp value mass]] := eqn i (sub i bi).
by rewrite mass value -EFinM lee_fin; exact (ler_wpM2r (ltW wp) (upper i bi)).
Qed.

(** Source for [aer_packing_heavy]: blueprint pk:new-retrace.
    Compare volume with mass on the union of the high cubes. *)
Theorem aer_packing_heavy (a : R) (B : set J) :
    (0 < a)%R -> B `<=` A -> (forall i, B i -> (a <= d i)%R) ->
    vol (region B) <= (a^-1)%:E * mu (region B).
Proof.
move=> ap sub lower.
have [mm mv meas eqn] := dens.
apply: (@aer_packing_union X J Q depth forest R vol mu a^-1 B mv mm
  (ltac:(by rewrite invr_gt0)) (fun i bi => (meas i (sub i bi)).1))=> i bi.
have [w [wp value mass]] := eqn i (sub i bi).
rewrite mass value -EFinM lee_fin mulrC ler_pdivlMr //.
by rewrite mulrC; exact (ler_wpM2r (ltW wp) (lower i bi)).
Qed.
End PackingDensities.
