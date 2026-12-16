(** MK2, proof of Lemma 8.2(r). The two tilt measures are the
    integrals over the plane bundle of the Hilbert norm of the
    projector difference and of the square of its operator norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype
  num_normedtype pseudometric_normed_Zmodule normed_module subtype_topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates Hom HomInner HomSpaceTopology EuclideanHomOperator
  InnerMetric InnerNorm InnerNormedTopology FiniteNormContinuity
  MetricSubsetBackground MeasureUP MeasureBasic MeasureDensity
  MeasurePushforward SummableRealFunctionUP RadonMeasureUP
  ContinuousRadonDensity RadonProperPushforward.
From Allard Require Import AllardGrassmann AllardVarifolds AllardHomInnerProduct
  AllardImageVarifoldMaps AllardImageVarifoldConstruction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Section8TiltMeasures.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation basis := (@coordinate_basisP R n).
Local Notation Q := (hom_inner_productP P P basis).
Local Notation X := (inner_metric_space P).
Local Notation Y := (inner_metric_space Q).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation Hilbert := (inner_norm Q).
Local Notation operator := (@euclidean_operator_norm R n n).

Variable T : projection_grassmann R n m.

Definition mk2_hilbert_tilt_weight (z : GB) : R :=
  Hilbert ((set_val z.2 : H) - set_val T).

Definition mk2_squared_tilt_weight (z : GB) : R :=
  operator ((set_val z.2 : H) - set_val T)^+2.

Definition mk2_hilbert_tilt (V : set GB -> \bar R) : set X -> \bar R :=
  measure_pushforward pi (measure_with_density V (real_total_integrand mk2_hilbert_tilt_weight)).

Definition mk2_squared_tilt (V : set GB -> \bar R) : set X -> \bar R :=
  measure_pushforward pi (measure_with_density V (real_total_integrand mk2_squared_tilt_weight)).

Local Lemma projector_difference_continuous :
  continuous (fun z : GB => ((set_val z.2 : H) - set_val T : Y)).
Proof.
have plane : continuous (fun z : GB => (set_val z.2 : Y)).
  move=> z.
  exact: (continuous_comp (@grassmann_bundle_plane_continuous R n m z)
    (@metric_subset_inclusion_continuous R Y (orthogonal_projectors R n m) z.2)).
move=> z.
apply: (@cvgB R [the pseudoMetricNormedZmodType R of Y]).
- exact: plane z.
- exact: cvg_cst.
Qed.

Lemma mk2_hilbert_tilt_weight_continuous : continuous (mk2_hilbert_tilt_weight : GB -> R^o).
Proof.
apply: (continuous_function_composition projector_difference_continuous).
have hilbert_continuous : continuous (fun y : Y => (`|y| : R^o)).
  exact: norm_continuous.
exact hilbert_continuous.
Qed.

Lemma mk2_squared_tilt_weight_continuous : continuous (mk2_squared_tilt_weight : GB -> R^o).
Proof.
have operator_continuous : continuous (fun y : Y => (operator y : R^o)).
  apply: (@seminorm_inner_bound_continuous R H _ Q operator
    (euclidean_operator_norm_is_norm R n n).1 1 ler01)=> y.
  by rewrite mul1r; exact: (allard_2_2_norm_comparison P P basis y).1.
have norm_difference := continuous_function_composition projector_difference_continuous
  operator_continuous.
have -> : (mk2_squared_tilt_weight : GB -> R^o) =
    (fun z : GB => operator ((set_val z.2 : H) - set_val T) *
      operator ((set_val z.2 : H) - set_val T)).
  by apply: funext=> z; rewrite /mk2_squared_tilt_weight expr2.
move=> z.
exact: (cvgM (norm_difference z) (norm_difference z)).
Qed.

Local Lemma tilt_density_pushforward_radon (V : set GB -> \bar R) (w : GB -> R^o) :
  is_varifold V -> continuous w -> (forall z, 0 <= w z) ->
  is_measure (measure_pushforward pi (measure_with_density V (real_total_integrand w))) /\
  is_radon_measure (measure_pushforward pi (measure_with_density V (real_total_integrand w))).
Proof.
move=> [measure_V radon_V] continuous_w nonnegative_w.
have measure_density := @measure_with_density_is_measure R GB V measure_V _
  (@continuous_radon_density_nonnegative R GB V measure_V w nonnegative_w).
have radon_density : is_radon_measure (measure_with_density V (real_total_integrand w)).
  apply: (@continuous_radon_density_radon R GB V measure_V radon_V w
    continuous_w nonnegative_w (@grassmann_bundle_closed_layer R n m)
    (@grassmann_bundle_open_layer R n m)
    (@grassmann_bundle_closed_layer_compact R n m)
    (@grassmann_bundle_open_layer_open R n m)).
  - move=> j z hz; exact: ltW.
  - move=> z hz; have [j _ hj] := @grassmann_bundle_open_layer_cover R n m z hz.
    by exists j => //; exact: ltW.
  - exact: (@grassmann_bundle_open_layer_cover R n m).
split; first exact: measure_pushforward_is_measure.
exact: (proper_continuous_radon_pushforward measure_density radon_density
  (@euclidean_metric_hausdorff R n) (@euclidean_metric_locally_compact R n)
  (@grassmann_bundle_point_continuous R n m) (@grassmann_bundle_point_proper R n m)).
Qed.

Theorem mk2_section8_tilt_radon (V : set GB -> \bar R) :
  is_varifold V ->
  (is_measure (mk2_hilbert_tilt V) /\ is_radon_measure (mk2_hilbert_tilt V)) /\
  (is_measure (mk2_squared_tilt V) /\ is_radon_measure (mk2_squared_tilt V)).
Proof.
move=> is_V; split.
- apply: (tilt_density_pushforward_radon is_V mk2_hilbert_tilt_weight_continuous).
  by move=> z; exact: inner_norm_nonnegative.
- apply: (tilt_density_pushforward_radon is_V mk2_squared_tilt_weight_continuous).
  by move=> z; exact: sqr_ge0.
Qed.

End Section8TiltMeasures.
