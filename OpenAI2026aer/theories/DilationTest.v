(** OpenAI (2026), Corollary 2.8. The variation on an
    unscaled ball in the parameter space of the chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP FiniteSignedRealIntegral MeasureIntegralUniqueness
  RadonCompactScalarIntegral CompactSupportFunctionUP.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerNormInequalities RealNormUP NormMetric InnerNormTopologyAdapters
  NormClassZeroTopology NormDifferentialUP NormClassOneUP NormRegularity
  HilbertFormCompactness MetricClosedBalls EuclideanClosedBallCompact CoveringFamilyUP
  MeasureScaleIntegral MeasureRestriction MeasurePushforward RestrictedIntegralIdentity
  RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel
  NormCoordinateSystemUP TensorUP Hom MeasureSubsetIntegral RealMetricBackground
  RealSubsetIntegralGraph.
From OpenAI2026aer Require Import BaseDilation DilationBall CoordinateGradient MassVariation
  VariationOpen ScalarSelection ScalarScale RealIntegrals CompactCoordinates.
From OpenAI2026aer Require Import TotalVariation VariationTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationTest.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation N := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation K := (@compactly_supported_continuous_functions R Y).
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).
Variables (a : T) (s : R).
Hypothesis sp : 0 < s.
Local Notation F := (aer_base_dilation a s).
Local Notation G := (aer_base_inverse a s).
Local Notation U := [set x : Y | N x < 1].
Local Notation D := (C a (4*s)).
Local Notation c := ((s^+m)^-1).
Local Notation shift mu := (measure_pushforward (G : Y -> Y) (measure_restrict mu D)).
Local Notation loc mu := (measure_scale c (shift mu)).
Variable g : Y -> R.
Hypotheses (kg : K g) (sg : real_function_support g `<=` B a s).
Local Notation f := (fun x : Y => g (F x)).

(** Source for [aer_dilation_test]: blueprint eq:lt:weighted-scalar
    and st:scaling. The pullback retains compact support inside
    the open unit ball. *)
Lemma aer_dilation_test : K f /\ real_function_support f `<=` U.
Proof.
have it x (_ : @setT T x) : norm_domain_interior N setT x by exists 1; split=> //.
have cl := norm_class_continuous (aer_dilation_class GT 1%N a s it).
have cf : continuous (F : Y -> Y) by move=> x; exact (aer_euclidean_class_continuous cl I).
have sub : real_function_support f `<=` U.
  have cs : closed ((F : Y -> Y) @^-1` (real_function_support g)).
    by apply: preimage_closed; [move=> x _; exact (cf x)|exact: real_function_support_closed].
  have inc : real_function_support f `<=` F @^-1` (real_function_support g).
    apply: (real_function_support_in_closed_set cs).
    by move=> x hx; exact (real_function_zero_off_support hx).
  move=> x hx; apply: (aer_dilation_open a sp x 1).1.
  by rewrite mul1r; exact (@sg _ (inc _ hx)).
split=> //; split.
- move=> x; exact (@continuous_comp Y Y (real_line_metric R) F g x (cf x) (kg.1 _)).
apply: (subclosed_compact (@real_function_support_closed R Y f)
  (@euclidean_closed_metric_ball_compact R m 0 1)).
by move=> x hx; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0;
  exact (ltW (sub x hx)).
Qed.
Variables (mu : set Y -> \bar R) (z : R).
Hypotheses (mm : is_measure mu) (rm : is_radon_measure mu).

(** Source for [aer_dilation_integral]: blueprint st:scaling
    and eq:lt:weighted-scalar. The restriction to the closed
    outer ball does not change the physical integral. *)
Theorem aer_dilation_integral :
  is_measure_integral mu (real_total_integrand g) z%:E ->
  is_measure_integral (loc mu) (real_total_integrand f) (c*z)%:E.
Proof.
move=> ig.
have cp : 0 < c by rewrite invr_gt0 exprn_gt0.
have mr := measure_restrict_is_measure mm D.
apply: (aer_scalar_scale_integral cp (measure_pushforward_is_measure (G : Y -> Y) mr)).
apply: (@aer_real_pushforward R Y _ mr Y G f z).
have md := borel_regular_borel_measurable mm (radon_borel_regular mm rm)
  (closed_borel_set (@metric_closed_ball_closed R Y a (4*s))).
apply: (@restricted_integral_zero_extension_iff R Y mu mm D _ _ md).2.
have on y (_ : D y) : f (G y) = g y by rewrite (aer_base_inverseK a sp).
have off y (out : ~ D y) : g y = 0.
  apply: real_function_zero_off_support=> hy; apply: out.
  apply: (le_trans (ltW (@sg _ hy))).
  by rewrite -{1}(mul1r s) (ler_pM2r sp) ler1n.
exact ((@real_subset_integral_total R Y mu D (fun y => f (G y)) g _ (fun y hy => esym (on y hy)) off).2 ig).
Qed.
End DilationTest.
