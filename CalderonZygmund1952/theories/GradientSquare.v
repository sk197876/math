(** Calderón–Zygmund (1952), Chapter I. A scale independent
    square integral bound from the mass of the smoothed trace. *)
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
From Federer Require Import NormRegularityFiniteSum.
From CalderonZygmund1952 Require Import CompactPartial PartialProducts
  KernelDilation ExteriorKernel RegularisedWeak GradientDilation GradientTrace
  FiniteMeasureWeak MatrixSquare.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientSquare.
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
Variables (G : 'I_m -> V -> R) (A : 'I_m -> 'I_m -> V -> R)
  (eta : V -> R) (a : R).
Local Notation W h j := (cz_gradient_difference (G j) h).
Local Notation K h i j := (cz_kernel_difference_at (A i j) h).
Local Notation rho h := (cz_kernel_dilate h eta).
Hypothesis nf : cz_newtonian_field G A eta a.

(** Source for [cz_smooth_trace]: OpenAI Lemma 2.4 and blueprint
    eq:weak:L2. Take the sum of the diagonal entries. *)
Lemma cz_smooth_trace : smooth eta.
Proof.
have eq : eta = (fun x => \sum_i A i i x).
  by apply: funext=> x; rewrite (cz_field_trace nf).
rewrite eq=> n.
apply: (@norm_class_finite_sum R V R^o N abs hN hR (fun _ => True)
  [the finType of 'I_m] (fun i => A i i) n).
- by move=> x _; exists 1; split=> //; exact: ltr01.
by move=> i; exact (cz_matrix_smooth nf i i n).
Qed.

Variables (h : R) (hp : 0 < h) (h1 : h <= 1).

(** Source for [cz_smoothing_density]: OpenAI Lemma 2.4.
    The dilates of the trace form an approximate identity up
    to the common factor a. *)
Lemma cz_smoothing_density :
  [ /\ smooth (rho h), cz_supported h (rho h),
       forall x, 0 <= rho h x & int (rho h) a ].
Proof.
split.
- exact (cz_smooth_dilate h^-1 (h^+m)^-1 cz_smooth_trace).
- move=> x far; rewrite /cz_kernel_dilate (cz_trace_supported nf) ?mulr0 //.
  have ip : 0 < h^-1 by rewrite invr_gt0.
  by rewrite inner_normZ (ger0_norm (ltW ip)) mulrC ltr_pdivlMr // mul1r.
- move=> x; apply: mulr_ge0 _ (cz_trace_nonnegative nf _).
  by rewrite invr_ge0 exprn_ge0 ?ltW.
exact (cz_dilated_integral nf hp h1).
Qed.

(** Source for [cz_gradient_square]: blueprint eq:weak:L2.
    The sum of the two trace densities majorises the absolute
    value of their difference and has mass twice a. *)
Theorem cz_gradient_square (i j : 'I_m) :
  cz_square_bound vol (fun x y => K h i j (x-y)) ((a+a)^+2).
Proof.
have [sr orr rn ri] := cz_smoothing_density.
have se := cz_smooth_trace.
have sw j := (cz_field_difference nf hp h1 j).
have kw u v : smooth (K h u v).
  have sk := cz_matrix_smooth nf u v.
  by move=> n; exact (norm_class_subtract
    (cz_smooth_dilate h^-1 (h^+m)^-1 sk n) (sk n)).
have ok u v : cz_supported 1 (K h u v).
  by move=> x far; exact (cz_difference_supported (cz_matrix_exterior nf u v) hp h1 far).
have sy u v : K h u v = K h v u by rewrite (cz_field_symmetric nf u v).
have sq : smooth (fun x => rho h x + eta x).
  by move=> n; exact (norm_class_add (sr n) (se n)).
have oq : cz_supported 1 (fun x => rho h x + eta x).
  by move=> x far; rewrite (orr x (le_lt_trans h1 far)) (cz_trace_supported nf far) add0r.
have dom x : `|\sum_i K h i i x| <= rho h x + eta x.
  rewrite (cz_trace_difference nf).
  by move: (ler_normB (rho h x) (eta x)); rewrite
    (ger0_norm (rn x)) (ger0_norm (cz_trace_nonnegative nf x)).
have qi := real_total_integral_add mv ri (cz_trace_integral nf).
have ap := cz_trace_mass nf.
apply: (@cz_matrix_square_bound R m 1 (fun j => W h j) (fun i j => K h i j)
  _ _ kw ok _ sy _ _ sq oq dom qi (addr_gt0 ap ap) i j).
- by move=> v; have [sv _ _] := sw v.
- by move=> v; have [_ ov _] := sw v.
by move=> u v; have [_ _ pv] := sw v; exact (pv u).
Qed.

End GradientSquare.
