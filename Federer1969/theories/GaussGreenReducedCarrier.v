(** Federer (1969), 4.5.6(1),(3), pp. 478–479. The rectifiable
    unit-variation carrier and the exterior-normal set agree up to
    Hausdorff null sets once the normal and upper-density arguments
    have been proved. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostBasic MeasureNullModification RadonMeasureUP MetricDensities
  HausdorffMeasure SubgraphCorePositiveDensityNull.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [gauss_green_reduced_carrier_variation]: the last
    comparison in the proof of 4.5.6(1),(3), p. 479. The given unit
    carrier D misses B only on a Hausdorff null set. Positive upper
    density of the variation on B then gives the reverse comparison. *)
Lemma gauss_green_reduced_carrier_variation (R : realType)
    (X : metricType R) j (mu : set X -> \bar R) (D B : set X) :
  is_measure mu -> is_radon_measure mu ->
  mu = measure_restrict (@hausdorff_measure R X j) D ->
  @hausdorff_measure R X j (D `\` B) = 0 ->
  (forall x, B x -> 0 < upper_metric_density j mu x) ->
  mu = measure_restrict (@hausdorff_measure R X j) B /\
  @hausdorff_measure R X j (~` B `&` [set x | 0 < upper_metric_density j mu x])
    = 0.
Proof.
move=> hm hRad eMu hDB hB.
pose H := @hausdorff_measure R X j.
have hH := @hausdorff_measure_is_measure R X j.
pose E := [set x | 0 < upper_metric_density j mu x].
have hD : mu (~` D) = 0.
  by rewrite eMu /measure_restrict setIC setICl (measure_empty hH).
have hDE : H (~` D `&` E) = 0.
  apply: (@subgraph_core_positive_density_hausdorff_null R X j mu
    (~` D `&` E) hm hRad).
  - apply: (@measure_null_subset R X mu hm (~` D `&` E) (~` D) _ hD).
    by move=> x [hx _].
  by move=> x [_ hx].
have hBD := @measure_null_subset R X H hH (B `\` D) (~` D `&` E)
  (fun x hx => conj hx.2 (hB x hx.1)) hDE.
split.
- rewrite eMu; apply: funext=> S.
  apply: (@measure_null_modification_value R X H hH _ _
    ((D `\` B) `|` (B `\` D)) (measure_null_union hH hDB hBD)).
  move=> x hx; split=> [[hxD hxS]|[hxB hxS]]; split=> //.
    by apply: contrapT => hnB; exact: hx (or_introl (conj hxD hnB)).
  by apply: contrapT => hnD; exact: hx (or_intror (conj hxB hnD)).
apply: (@measure_null_subset R X H hH _ ((D `\` B) `|` (~` D `&` E))
  _ (measure_null_union hH hDB hDE)).
move=> x [hnB hE]; case: (pselect (D x))=> hx; [left|right]; by split.
Qed.
