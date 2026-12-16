(** MK2, proof of Lemma 8.2(r). Apply the squared-tilt bound to
    the restriction of the varifold over a compact subset of
    the base, in particular over each witnessing closed ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype
  num_normedtype pseudometric_normed_Zmodule normed_module subtype_topology.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNorm
  RadonMeasureUP RadonBorelRegularity MetricSubsetBackground MeasureUP MeasureBasic MeasureRestriction
  MeasureDensity MeasureDensityUP MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeIntegral ContinuousRadonDensity
  RestrictedUpperIntegral RestrictedFunctionMeasurability SummableRealFunctionUP
  SummableRealNormed TotalScalarLpUP NormMetric RealNormUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation.
From MK2 Require Import ProjectionHilbertTilt SquaredTiltHolder Section8TiltMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Section8TiltBallBound.
Variables (R : realType) (n m : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (V : set GB -> \bar R) (T : projection_grassmann R n m).
Hypothesis is_V : is_varifold V.

Variable C : set X.
Hypothesis compact_C : compact C.
Local Notation A := (pi @^-1` C).
Local Notation nu := (measure_restrict V A).
Local Notation density w := (measure_with_density V (real_total_integrand w)).
Local Notation hilbert_weight := (mk2_hilbert_tilt_weight T).
Local Notation squared_weight := (mk2_squared_tilt_weight T).

Local Lemma compact_preimage : compact A.
Proof. exact: grassmann_bundle_point_proper compact_C. Qed.

Local Lemma restricted_tilt_integral (w : GB -> R^o) :
  continuous w -> (forall z, 0 <= w z) ->
  is_measure_integral nu (real_total_integrand w) (fine (density w A))%:E /\
  0 <= fine (density w A).
Proof.
move=> continuous_w nonnegative_w.
have [measure_V radon_V] := is_V.
have measure_nu := measure_restrict_is_measure measure_V A.
have measurable_A : measure_measurable V A.
  exact: (radon_compact_measurable measure_V radon_V compact_preimage).
have measurable_w := @continuous_radon_density_measurable R GB V measure_V radon_V w continuous_w.
have measurable_restricted := measurable_function_for_restricted_measure measure_V A measurable_w.
have nonnegative_restricted := @continuous_radon_density_nonnegative R GB nu measure_nu w nonnegative_w.
have [integral nonnegative] := nonnegative_measurable_function_integral measure_nu
  measurable_restricted nonnegative_restricted.
have value := measure_upper_integral_unique (measure_upper_integral_specification _ _) integral.2.1.
rewrite (restricted_upper_integral_zero_extension measure_V (real_total_integrand w) measurable_A)
  -/(measure_subset_upper_integral V A (real_total_integrand w))
  -(measure_with_density_laws V (real_total_integrand w) A) in value.
rewrite -value in integral nonnegative.
have finite := @continuous_radon_density_compact_finite R GB V measure_V radon_V w
  continuous_w A compact_preimage.
have finite_density : density w A \is a fin_num by rewrite (ge0_fin_numE nonnegative).
by rewrite fineK //; split; last exact: fine_ge0.
Qed.

Theorem mk2_section8_squared_tilt_bound :
  fine (mk2_hilbert_tilt T V C)^+2 <=
  2 * m%:R * fine (varifold_weight V C) * fine (mk2_squared_tilt T V C).
Proof.
have [measure_V radon_V] := is_V.
have measure_nu := measure_restrict_is_measure measure_V A.
have hilbert_nonnegative z : 0 <= hilbert_weight z := inner_norm_nonnegative _ _.
have hilbert_continuous := @mk2_hilbert_tilt_weight_continuous R n m T.
have [integral_hilbert _] := restricted_tilt_integral
  hilbert_continuous hilbert_nonnegative.
have continuous_square : continuous (fun z : GB => (hilbert_weight z)^+2 : R^o).
  have -> : (fun z : GB => (hilbert_weight z)^+2 : R^o) =
      (fun z : GB => (hilbert_weight z * hilbert_weight z : R^o)).
    by apply: funext=> z; rewrite expr2.
  move=> z; exact: (cvgM (hilbert_continuous z) (hilbert_continuous z)).
have [integral_hilbert_square nonnegative_hilbert_square] :=
  restricted_tilt_integral continuous_square (fun z => sqr_ge0 (hilbert_weight z)).
have [integral_squared _] := restricted_tilt_integral
  (@mk2_squared_tilt_weight_continuous R n m T) (fun z => sqr_ge0 _).
have measurable_hilbert := real_integrand_measurable_scalar_norm measure_nu integral_hilbert.1.
have mass_nu : nu setT = (fine (varifold_weight V C))%:E.
  have finite : V A \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_V A)).
    exact: (@radon_compact_finite R GB V radon_V A compact_preimage).
  by rewrite /measure_restrict setIT /varifold_weight fineK.
have pointwise z : (hilbert_weight z)^+2 <= 2 * m%:R * squared_weight z.
  exact: (mk2_8_2_projector_hilbert_bound (projection_grassmannP z.2)
    (projection_grassmannP T)).
exact: (mk2_integrated_squared_tilt_comparison measure_nu mass_nu measurable_hilbert
  hilbert_nonnegative nonnegative_hilbert_square integral_hilbert integral_hilbert_square
  integral_squared pointwise).
Qed.

End Section8TiltBallBound.
