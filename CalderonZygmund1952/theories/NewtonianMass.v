(** OpenAI Lemma 2.4. The mass of the smoothed trace and
    existence of the regularised Newtonian field. *)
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
  CellIntegrals GradientTrace.
From Federer Require Import NormRegularityFiniteSum StieltjesDistributionFunction.
From Federer Require Import RealPowerContinuity RealPowerNaturalHausdorff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NewtonianMass.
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

(** Source for [cz_positive_mass]: OpenAI Lemma 2.4.
    A nonnegative continuous function positive at zero has
    positive integral. Compare with a constant on a small ball. *)
Lemma cz_positive_mass (f : V -> R) (a : R) :
  norm_class_zero N abs (fun _ => True) f ->
  (forall z, 0 <= f z) -> 0 < f 0 -> int f a -> 0 < a.
Proof.
move=> cf fn fp fi.
have ep : 0 < f 0/2 by lra.
have [r [rp low]] := (cf 0 I).2 _ ep.
have hp : 0 < r/2 by lra.
have mi := borel_regular_borel_measurable mv (euclidean_lebesgue_borel_regular R m)
  (closed_borel_set (@metric_closed_ball_closed R X 0 (r/2))).
have ci := cz_constant_integral mv (f 0/2) mi (euclidean_closed_ball_normalized_volume _ (ltW hp)).
have op := (euclidean_unit_ball_volumeE R m).2.
apply: (lt_le_trans (mulr_gt0 ep (mulr_gt0 op (exprn_gt0 m hp)))).
apply: (real_total_integral_le mv ci fi)=> x.
case: (pselect (B 0 (r/2) x))=> hx.
- rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) hx) mulr1.
  have nx : N x <= r/2.
    by move: hx; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
  have small : N x < r by lra.
  have est := low x I small.
  rewrite add0r ltr_norml in est; move/andP: est=> [le _]; lra.
by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X _) hx) mulr0; exact: fn.
Qed.

(** Source for [cz_newtonian_field_exists]: OpenAI Lemma 2.4,
    blueprint eq:weak:L2 and eq:cancel:difference. Use the
    explicit field in every positive dimension. *)
Theorem cz_newtonian_field_exists :
  (0 < m)%N ->
  exists (d : R -> R) (a : R),
    cz_newtonian_field (@cz_newtonian R m) (@cz_hessian R m d) (cz_trace_density d) a.
Proof.
move=> mp.
have [d [_ sd dg dn off]] := cz_cutoff_derivative R.
have [sg sa] := cz_newtonian_smooth m sd.
have [nn eq] := cz_trace_positive m dn.
have supp := @cz_trace_compact R m d off.
have pos : 0 < @cz_trace_density R m d 0 by rewrite eq ltr0n.
have st : smooth (@cz_trace_density R m d).
  move=> n.
  apply: (@norm_class_finite_sum R V R^o N abs hN hR (fun _ => True)
    [the finType of 'I_m] (fun i => @cz_hessian R m d i i) n).
  - by move=> x _; exists 1; split=> //; exact: ltr01.
  by move=> i; exact (sa i i n).
have ct := @norm_class_continuous R V R^o N abs hN hR (fun _ => True)
  _ _ (st 0%N).
have [a ai] := cz_compact_integral ct supp.
exists d, a; constructor=> //.
- by move=> i j; exact (cz_newtonian_partial i j dg).
- by move=> i j; exact (cz_hessian_symmetric d i j).
- by move=> j x s sp far away; exact (cz_newtonian_exterior j sp far away).
- by move=> i j; exact (cz_hessian_exterior i j off).
exact (cz_positive_mass ct nn pos ai).
Qed.

End NewtonianMass.
