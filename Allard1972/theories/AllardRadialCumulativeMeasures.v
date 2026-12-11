(** Allard (1972), proof of 5.1(1), pp. 444–445.
    The radial mass and normal term have as their Stieltjes
    measures the images under the radius of V and of B dV.
    A closed lower half-line gives the closed ball in the
    two right-continuous cumulative functions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype
  num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormedTopology MetricClosedBalls EuclideanClosedBallCompact
  RealMetricBackground RealLineBoundedCompact ProperMapUP ProperMapComposition RadonProperPushforward
  MeasureUP MeasurePushforward MeasureDensity RadonMeasureUP SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadialFirstVariation
  AllardRadialNormalDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardRadialCumulativeMeasures.
Variables (R : realType) (n k : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation S := (real_line_metric R).
Local Notation N := (inner_norm P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation cb := (@metric_closed_ball R X).
Local Notation normal := (@radial_normal_term R n k).

Definition allard_base_radius (x : X) : S := N x.

Lemma allard_base_radius_continuous : continuous allard_base_radius.
Proof. exact: (@norm_continuous R X). Qed.

Lemma allard_base_radius_lower_ray t :
  allard_base_radius @^-1` [set r | r <= t] = cb (0 : X) t.
Proof.
apply/seteqP; split=> x hx.
- by change (N (0-x) <= t); rewrite sub0r inner_normN.
- change (is_true (N (0-x) <= t)) in hx.
  by rewrite sub0r inner_normN in hx.
Qed.

Lemma allard_base_radius_proper : is_proper_map allard_base_radius.
Proof.
move=> K compact_K.
have [b hb] := @filter_ex _ _ proper_pinfty_nbhs _ (compact_bounded compact_K).
have closed_preimage : closed (allard_base_radius @^-1` K).
  apply: preimage_closed.
  - by move=> x _; exact: (@allard_base_radius_continuous x).
  - exact: (compact_closed (@metric_hausdorff R S) compact_K).
have compact_preimage := @euclidean_closed_metric_ball_compact R n 0 b.
apply: (subclosed_compact closed_preimage compact_preimage)=> x hx.
rewrite -allard_base_radius_lower_ray.
have radius_bound := hb (allard_base_radius x) hx.
change (is_true (`|N x| <= b)) in radius_bound.
by rewrite (ger0_norm (inner_norm_nonnegative P x)) in radius_bound.
Qed.

Definition allard_bundle_radius (z : GB) : S := allard_base_radius z.1.

Local Lemma allard_bundle_radius_continuous : continuous allard_bundle_radius.
Proof.
move=> z.
exact: (continuous_comp (@grassmann_bundle_point_continuous R n k z)
  (@allard_base_radius_continuous z.1)).
Qed.

Local Lemma allard_bundle_radius_proper : is_proper_map allard_bundle_radius.
Proof.
exact: (proper_map_composition (@grassmann_bundle_point_proper R n k)
  allard_base_radius_proper).
Qed.

Lemma allard_radius_line_locally_compact : locally_compact [set: S].
Proof.
move=> t _; rewrite withinET.
exists (@metric_closed_ball R S t 1); last split.
- apply/nbhs_ballP; exists 1; first exact: ltr01.
  by move=> y; rewrite ballEmdist /=; exact: ltW.
- exact (@real_line_boundedly_compact R t 1 (@ler01 R)).
- exact: metric_closed_ball_closed.
Qed.

Definition allard_radial_mass_measure (V : set GB -> \bar R) : set S -> \bar R :=
  measure_pushforward allard_bundle_radius V.

Definition allard_radial_normal_measure (V : set GB -> \bar R) : set S -> \bar R :=
  measure_pushforward allard_bundle_radius (measure_with_density V (real_total_integrand normal)).

Theorem allard_radial_cumulative_measures_radon (V : set GB -> \bar R) :
  is_varifold V ->
  (is_measure (allard_radial_mass_measure V) /\ is_radon_measure (allard_radial_mass_measure V)) /\
  (is_measure (allard_radial_normal_measure V) /\ is_radon_measure (allard_radial_normal_measure V)).
Proof.
have radius_image U : is_varifold U ->
    is_measure (measure_pushforward allard_bundle_radius U) /\
    is_radon_measure (measure_pushforward allard_bundle_radius U).
  move=> [measure_U radon_U]; split; first exact: measure_pushforward_is_measure.
  exact: (proper_continuous_radon_pushforward measure_U radon_U (@metric_hausdorff R S)
    allard_radius_line_locally_compact allard_bundle_radius_continuous allard_bundle_radius_proper).
move=> is_V; split; first exact: radius_image.
exact: (radius_image _ (allard_radial_normal_density is_V)).
Qed.

Theorem allard_radial_cumulative_measuresE (V : set GB -> \bar R) (t : R) :
  allard_radial_mass_measure V [set r | r <= t] = varifold_weight V (cb 0 t) /\
  allard_radial_normal_measure V [set r | r <= t] =
    measure_with_density V (real_total_integrand normal) (pi @^-1` cb 0 t).
Proof.
have eq_preimage : allard_bundle_radius @^-1` [set r | r <= t] = pi @^-1` cb 0 t.
  by rewrite -allard_base_radius_lower_ray.
by rewrite /allard_radial_mass_measure /allard_radial_normal_measure /varifold_weight
  /measure_pushforward eq_preimage.
Qed.

End AllardRadialCumulativeMeasures.
