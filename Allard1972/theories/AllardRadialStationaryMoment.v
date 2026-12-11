(** Allard (1972), proof of 5.1(2), pp. 445–446.
    A null first variation on the outer ball makes all the
    radial variation terms zero, including at radii of zero mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  Bilinear MetricClosedBalls MeasureUP MeasureBasic MeasureAlmostBasic RadonMeasureUP MeasureIntegralUP
  MeasureConullZeroIntegral
  MeasurableFunctionUP SummableRealFunctionUP PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardRadialKappa AllardRadialVariationCumulative AllardRadialVariationBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardRadialStationaryMoment.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation cb r := (@metric_closed_ball R X 0 r).
Variables (V : set GB -> \bar R) (eta : E -> E).
Local Notation variation := (total_first_variation V).

Theorem allard_radial_stationary_moment (t s : R) :
  is_varifold V -> is_radon_measure variation ->
  (forall v, N (eta v) <= 1) ->
  (forall v, is_measure_measurable_function variation
    (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))) ->
  0 < t -> t <= s -> variation (cb s) = 0%E ->
  allard_radial_variation_cumulative eta variation t = 0 /\
  is_measure_integral variation (real_total_integrand (fun x : X =>
    @euclidean_inner_product R n (allard_radial_kappa V t x) (eta x))) 0%E.
Proof.
move=> is_V radon_variation bounded_eta measurable_eta t0 ts zero_s.
have measure_variation := total_first_variation_is_measure is_V.
have sub_ball : cb t `<=` cb s by move=> x hx; exact: le_trans hx ts.
have zero_t := @measure_null_subset R X variation measure_variation _ _ sub_ball zero_s.
split.
- have h := @allard_radial_variation_cumulative_bound R n variation eta t
    measure_variation radon_variation bounded_eta measurable_eta t0.
  by move: h; rewrite zero_t fine0 mulr0 normr_le0=> /eqP.
- apply: (@measure_almost_zero_integral R X variation measure_variation).
  apply: (@measure_null_subset R X variation measure_variation _ _ _ zero_t)=> x outside.
  apply: contrapT=> not_in_ball; apply: outside.
  apply/real_total_integrand_graph; rewrite /allard_radial_kappa.
  case: ifP=> in_ball; first by exfalso; exact: not_in_ball in_ball.
  by rewrite (bil0l (inner_bilinear P)).
Qed.

End AllardRadialStationaryMoment.
