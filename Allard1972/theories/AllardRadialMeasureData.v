(** Allard (1972), proof of 5.1(1), p. 445.
    All the radial measures used in the balance are Radon
    and carried by the nonnegative radii. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealMetricBackground MeasureUP MeasureDensity MeasurePushforward
  RadonMeasureUP MeasurableFunctionUP SummableRealFunctionUP ContinuousRadonDensity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardRadialCumulativeMeasures AllardRadialCumulativeFiniteness AllardRadialVariationCumulative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialMeasureData.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation S := (real_line_metric R).
Variables (V : set GB -> \bar R) (eta : E -> E).
Local Notation variation := (total_first_variation V).
Local Notation pos := (allard_radial_positive_variation_measure eta variation).
Local Notation neg := (allard_radial_negative_variation_measure eta variation).
Local Notation neg_ray := [set t : S | t < 0].
Local Notation radial mu := (is_measure mu /\ is_radon_measure mu /\ mu neg_ray = 0%E).

Theorem allard_radial_measure_data :
  is_varifold V -> is_radon_measure variation ->
  (forall x, N (eta x) <= 1) ->
  (forall v, is_measure_measurable_function variation
    (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))) ->
  [ /\ radial (allard_radial_mass_measure V), radial pos & radial neg ].
Proof.
move=> is_V radon_Vdelta bounded_eta meas_eta.
have [[measure_mass radon_mass] _] := allard_radial_cumulative_measures_radon is_V.
have measure_Vdelta := total_first_variation_is_measure is_V.
have [[measure_pos radon_pos] [measure_neg radon_neg]] :=
  allard_radial_variation_measures_radon measure_Vdelta radon_Vdelta bounded_eta meas_eta.
have negative_mass : allard_radial_mass_measure V neg_ray = 0%E.
  exact: (@allard_radius_image_negative_null R GB V (@allard_bundle_radius R n k)
    (varifold_measure is_V) (fun z => inner_norm_nonnegative P z.1)).
have negative_density (f : X -> R) : (forall x, 0 <= f x) ->
    measure_pushforward (@allard_base_radius R n)
      (measure_with_density variation (real_total_integrand f)) neg_ray = 0%E.
  move=> f0.
  have hm := @measure_with_density_is_measure R X variation measure_Vdelta _
    (@continuous_radon_density_nonnegative R X variation measure_Vdelta f f0).
  exact: (@allard_radius_image_negative_null R X _ (@allard_base_radius R n) hm (inner_norm_nonnegative P)).
have negative_pos : pos neg_ray = 0%E by apply: negative_density=> x; rewrite le_max lexx orbT.
have negative_neg : neg neg_ray = 0%E by apply: negative_density=> x; rewrite le_max lexx orbT.
split.
- exact: conj measure_mass (conj radon_mass negative_mass).
- exact: conj measure_pos (conj radon_pos negative_pos).
- exact: conj measure_neg (conj radon_neg negative_neg).
Qed.

End RadialMeasureData.
