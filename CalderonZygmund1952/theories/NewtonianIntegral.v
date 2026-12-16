(** OpenAI Lemma 2.4. The integral of the absolute value of a
    component of the compact field is bounded at every scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From Federer Require Import EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP TopologicalBorel
  EuclideanClosedBallCompact.
From Federer Require Import TensorUP Hom FiniteCoordinates RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityBilinear
  NormDifferentialScalarProduct NormRegularityOperations NormDifferentialSubtraction
  FiniteNormEquivalence SmoothCompactSet NormCompactScalarSummability
  EuclideanDistributionMeasureContext CompactScalarKernelDirectional
  CompactScalarDirectionalIntegralZero EllipticMixedDirectionals.
From Federer Require Import NormHigherCurveDerivativeUP
  ContinuousMultilinearSealed ScalarSmoothSequenceUP ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth.
From Federer Require Import NormDifferentialLinear NormDifferentialArithmetic
  ProductInnerDifferential InnerProductUP LaplacianRadialProfile LaplacianRadialPower
  RealPower RealPowerDifferential RealPowerSuccessor RealPowerLogarithm.
From Federer Require Import NormDifferentialLocal.
From CalderonZygmund1952 Require Import ProfileCutoff CompactPartial RadialDenominator
  NewtonianDifferential NewtonianTrace ExteriorKernel NewtonianExterior
  CellIntegrals GradientTrace GradientDilation NewtonianMass NewtonianBound.
From Federer Require Import EuclideanCoordinateMetric EssentialKernelRadialPowerIntegral
  StieltjesDistributionFunction.
From Federer Require Import RealPowerContinuity RealPowerNaturalHausdorff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NewtonianIntegral.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation field := (@is_norm_class_one_field R V R^o N abs (fun _ => True)).
Local Notation der := (@has_norm_partial_derivative R m R^o abs).
Local Notation ip := (@euclidean_inner_product R m).
Local Notation q := (fun x : V => ip x x).
Local Notation g := (@ScalarUnitCutoff.value R).
Local Notation laws := (@ScalarUnitCutoff.laws R).
Local Notation cls := (norm_class_all_orders hR hR (fun _ => True)).
Local Notation lin := (@scalar_coefficient_linear_map R R^o).
Local Notation dif := (@has_norm_differential R R^o R^o abs abs (fun _ => True)).
Local Notation inside := (@norm_domain_interior R V N (fun _ => True)).
Local Notation T := (@cz_denominator R m).
Local Notation p := (- m%:R / 2 : R).
Local Notation u := (fun x => real_power (T x) p).
Local Notation v := (fun x => real_power (T x) (p-1)).
Local Notation G := (@cz_newtonian R m).
Local Notation W h j := (cz_gradient_difference (G j) h).
Local Notation rad := (@essential_kernel_ball_power_integrand R m (1 - m%:R) 1).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).

(** Source for [cz_absolute_continuous]: OpenAI Lemma 2.4.
    The absolute value preserves the modulus of continuity. *)
Lemma cz_absolute_continuous (f : V -> R) :
  cont f -> cont (fun x => `|f x|).
Proof.
move=> cf x _; have [op near] := cf x I; split=> // e ep.
have [r [rp low]] := near e ep.
exists r; split=> // y _ small.
exact (le_lt_trans (ler_dist_dist _ _) (low y I small)).
Qed.

(** Source for [cz_radial_integral]: OpenAI Lemma 2.4 and Federer
    5.2.7, p. 542. The power 1-m cancels the Jacobian in polar
    coordinates. The remaining interval has length one. *)
Lemma cz_radial_integral :
  (0 < m)%N -> int rad (m%:R * omega).
Proof.
move=> mp.
have eq : (m%:R : R) + (1 - m%:R) = 1 by ring.
have ep : 0 < (m%:R : R) + (1 - m%:R) by rewrite eq.
have ri := @essential_kernel_ball_power_integral R m (1 - m%:R) 1 mp
  ep ltr01.
by rewrite eq invr1 real_power_one_base !mulr1 in ri.
Qed.

(** Source for [cz_primitive_integral]: OpenAI Lemma 2.4,
    blueprint eq:lt:new-potential-bounds. Use the same majorant
    on the whole unit ball for all positive scales up to one. *)
Theorem cz_primitive_integral (j : 'I_m) (h : R) :
  (0 < m)%N -> 0 < h -> h <= 1 ->
  exists b, int (fun x => `|W h j x|) b /\ b <= 2 * (m%:R * omega).
Proof.
move=> mp hp h1.
have [d [a nf]] := cz_newtonian_field_exists R mp.
have [sw ow _] := cz_field_difference nf hp h1 j.
have cf := cz_absolute_continuous (norm_class_continuous (sw 0%N)).
have off : cz_supported 1 (fun x => `|W h j x|).
  by move=> x far; rewrite (ow _ far) normr0.
have [b bi] := cz_compact_integral cf off.
exists b; split=> //.
have ri := @real_total_integral_scale R X vol mv rad _ 2 (cz_radial_integral mp).
exact (real_total_integral_le mv bi ri (cz_primitive_bound j mp hp h1)).
Qed.

End NewtonianIntegral.
