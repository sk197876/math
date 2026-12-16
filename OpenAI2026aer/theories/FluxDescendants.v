(** OpenAI (2026), Lemma 6.2. The subcubes of large density. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction MeasureCountableClosure.
From OpenAI2026aer Require Import PackingForest PackingDensities.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxDescendants.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

Hypothesis forest : aer_packing_forest Q depth.
Variable R : realType.
Local Notation measure := (set X -> \bar R).
Local Notation fstQ := (@aer_packing_first X J Q depth).
Local Notation region A := (\bigcup_(i in A) Q i).
Local Open Scope ereal_scope.
Variables (A : set J) (d : J -> R).

(** Source for [aer_flux_dense]: blueprint eq:pk:bad-volume.
    Take all subcubes of density strictly greater than b.
    The union agrees with the union of the maximal ones. *)
Definition aer_flux_dense i b :=
  [set j | [ /\ A j, Q j `<=` Q i & (b < d j)%R ]].

Local Notation high i b := (region (aer_flux_dense i b)).

(** Source for [aer_flux_inside]: blueprint eq:pk:bad-volume. *)
Lemma aer_flux_inside i b : high i b `<=` Q i.
Proof. by move=> x [j [_ inc _] qj]; exact (inc x qj). Qed.

(** Source for [aer_flux_safe]: blueprint eq:pk:reverse-fraction.
    Identify the good points of the cube, including points
    on a dyadic boundary. *)
Lemma aer_flux_safe i b x :
    (Q i `\` high i b) x <->
    Q i x /\ forall j, A j -> Q j `<=` Q i -> Q j x -> (d j <= b)%R.
Proof.
split=> [[qi safe]|[qi safe]]; split=> //.
- move=> j aj sub qj; rewrite leNgt; apply/negP=> heavy.
  apply: safe; exists j=> //; by split.
by move=> [j [aj sub gt] qj]; move: gt; rewrite ltNge (safe j aj sub qj).
Qed.

Variables (mu vol : measure).
Hypothesis dens : @aer_packing_densities X J Q R A d mu vol.

(** Source for [aer_flux_dense_measurable]: blueprint eq:pk:bad-volume. *)
Lemma aer_flux_dense_measurable i b :
    measure_measurable mu (high i b) /\ measure_measurable vol (high i b).
Proof.
have [mm mv meas _] := dens.
split.
- apply: (@measure_measurable_countable_union R X J mu mm _ Q
    (ltac:(exact: countableP))).
  by move=> j [aj _ _]; exact (meas j aj).1.
apply: (@measure_measurable_countable_union R X J vol mv _ Q
  (ltac:(exact: countableP))).
by move=> j [aj _ _]; exact (meas j aj).2.
Qed.

(** Source for [aer_flux_dense_volume]: blueprint eq:pk:bad-volume.
    Use the estimate for disjoint maximal descendants in
    the forest before applying the projection identity. *)
Theorem aer_flux_dense_volume i b :
    (0 < b)%R -> vol (high i b) <= (b^-1)%:E* mu (Q i).
Proof.
move=> bp.
have bb : aer_flux_dense i b `<=` A by move=> j [aj _ _].
have lower j : aer_flux_dense i b j -> (b <= d j)%R
  by move=> [_ _ gt]; exact (ltW gt).
have pre := @aer_packing_heavy X J Q depth forest R A d mu vol dens
  b (aer_flux_dense i b) bp bb lower.
have [mm _ _ _] := dens.
have bn : 0 <= (b^-1)%:E by rewrite lee_fin invr_ge0; exact (ltW bp).
exact (le_trans pre (lee_wpmul2l bn (measure_mono mm (@aer_flux_inside i b)))).
Qed.
End FluxDescendants.
