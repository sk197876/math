(** O'Neil (1963), Lemma 1.5, equation (1.7), p. 133.
    The weighted measure of a rearranged superlevel set is
    the initial rearrangement integral at the distribution
    value. Its finite right endpoint has zero weighted mass. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureSplit MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic MeasureDensityUP MeasureDensity MeasureDensityNullSets
  DerivationIntegral MeasurableFunctionUP PartialFunctionBasic PartialExtendedOrderLoci MeasureSubsetIntegral
  LebesgueScalarMeasure EuclideanLebesgueBoxes.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedSuperlevels RearrangedPositiveDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedWeightedSuperlevels.
Variables (R : realType) (X Y : choiceType) (mu : set X -> \bar R) (eta : set Y -> \bar R).
Variables (f : X -> R) (g : Y -> R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation measure_Leb := (lebesgue_scalar_is_measure R).
Local Notation distribution := (@oneil_1_2_distribution R X mu f).
Local Notation star_f := (@oneil_1_2_rearrangement R X mu f).
Local Notation star_g := (@oneil_1_2_rearrangement R Y eta g).
Local Notation density := (partial_function_total (fun t : R =>
  (@oneil_1_5_positive_rearranged_density R Y eta g t : extended_real_line R))).
Local Notation nu := (measure_with_density Leb density).
Local Notation interval t := [set x : R | x \in `]0,t[].
Local Notation S v := [set t : R | 0 < t /\ (v%:E < star_f t)%E].

Theorem oneil_1_5_rearranged_weighted_superlevel (v : R) :
  is_measure mu -> (forall a, measure_measurable mu [set x | a < `|f x|]) ->
  is_measure_measurable_function Leb density -> 0 <= v -> (distribution v < +oo)%E ->
  nu (S v) = (distribution v*oneil_1_2_rearranged_average eta g (fine (distribution v)))%E.
Proof.
move=> measure_mu measured_f measured_density v0 finite.
have density0 := @oneil_1_5_positive_rearranged_density_nonnegative R Y eta g.
have measure_nu := @measure_with_density_is_measure R R Leb measure_Leb density density0.
have d_fin : distribution v \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
pose d := fine (distribution v).
have d_value : distribution v=d%:E := esym (fineK d_fin).
have d0 : 0 <= d by move: (measure_nonnegative measure_mu [set x | v < `|f x|]); rewrite -/(distribution v) d_value lee_fin.
have lower : interval d `<=` S v.
  move=> t; rewrite /mkset in_itv /= => /andP[t0 td]; split=> //.
  apply: (@oneil_1_2_rearranged_superlevel_bounds R X mu f measure_mu measured_f v t v0).1.
  by rewrite d_value lte_fin.
have upper : S v `<=` interval d `|` [set d].
  move=> t [t0 above].
  have compare := (@oneil_1_2_rearranged_superlevel_bounds R X mu f measure_mu measured_f v t v0).2 above.
  move: compare; rewrite d_value lee_fin le_eqVlt=> /orP[/eqP ->|td]; first by right.
  by left; rewrite /mkset in_itv /= t0 td.
have singleton := @measure_density_null_set R R Leb nu measure_Leb density [set d]
  (measure_with_density_laws Leb density) (@lebesgue_scalar_singleton R d).
have upper_mass := @measure_binary_cover R R nu measure_nu _ _ _ upper.
rewrite singleton adde0 in upper_mass.
have equal : nu (S v)=nu (interval d) by apply/eqP; rewrite eq_le upper_mass (measure_mono measure_nu lower).
rewrite equal d_value -/d.
case: (eqVneq d 0)=> [->|d_ne].
- have empty : interval 0 = (set0 : set R).
    by apply/seteqP; split=> t //; rewrite /mkset in_itv /= => /andP[t0 lt0]; move: (lt_trans t0 lt0); rewrite ltxx.
  by rewrite empty (measure_empty measure_nu) mul0e.
have d_pos : 0 < d by rewrite lt_def d_ne d0.
have I := @nonnegative_density_subset_integral R R Leb density (interval d)
  measure_Leb measured_density density0 (@lebesgue_scalar_open_interval_measurable R 0 d).
have nu_value := measure_upper_integral_unique (measure_upper_integral_specification _ _) I.2.1.
have positive t : interval d t -> 0 < t by rewrite /mkset in_itv /= => /andP[].
have density_replace := @oneil_1_5_positive_rearranged_density_subset R Y eta g (interval d) positive.
rewrite /oneil_1_2_rearranged_average -density_replace /measure_subset_upper_integral -nu_value.
by rewrite muleA -EFinM mulfV ?mul1e.
Qed.

End RearrangedWeightedSuperlevels.
