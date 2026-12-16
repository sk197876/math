(** OpenAI (2026), Lemma 6.2. The part of the cube with bounded densities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.
From OpenAI2026aer Require Import PackingForest PackingDensities FluxDescendants.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxControlled.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

Hypothesis forest : aer_packing_forest Q depth.
Variable R : realType.
Local Notation measure := (set X -> \bar R).
Local Notation fstQ := (@aer_packing_first X J Q depth).
Local Notation region A := (\bigcup_(i in A) Q i).
Variables (A : set J) (d : J -> R).
Variables (mu vol N : measure).
Hypothesis dens : @aer_packing_densities X J Q R A d mu vol.
Local Notation high i b := (region (@aer_flux_dense X J Q R A d i b)).
Local Notation rest i b := (Q i `\` high i b).

(** Source for [aer_flux_controlled]: blueprint eq:pk:cube-range
    and eq:pk:reverse-fraction. The parameter L will be a
    small positive power of the band parameter. *)
Definition aer_flux_controlled (i : J) (e b L : R) :=
  [ /\ A i, e/L^+8 <= d i <= L^+2* e &
    (((L^+10)^-1)%:E* mu (Q i) <= mu (rest i b))%E ].

(** Source for [aer_flux_controlled_mass]: blueprint
    eq:pk:reverse-fraction. The lower bound for the mass
    remaining after exclusion gives both lower bounds. *)
Lemma aer_flux_controlled_mass (i : J) (L e b v g : R) :
    A i -> 0 < v -> mu (Q i) = (d i* v)%:E ->
    (g%:E <= mu (rest i b))%E ->
    d i <= L^+2* e -> e/L^+8 <= g/v ->
    (L^+10)^-1*(d i* v) <= g ->
    aer_flux_controlled i e b L.
Proof.
move=> ai vp mass good upper lower part.
have [mm _ _ _] := dens.
have sub : rest i b `<=` Q i by move=> x [].
have small := le_trans good (measure_mono mm sub).
rewrite mass lee_fin in small.
split=> //.
- apply/andP; split=> //.
  rewrite ler_pdivlMr // in lower.
  by have := le_trans lower small; rewrite (ler_pM2r vp).
by apply: le_trans _ good; rewrite mass -EFinM lee_fin.
Qed.
End FluxControlled.
