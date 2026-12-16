(** OpenAI (2026), Lemma 7.1. The mass comparison on a compact carrier *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLocal ProductInnerDifferential NormBoundedLinearTopology
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormClassZeroWhole EuclideanDistributionMeasureContext NormPowerScalar
  NormClassOneDirectionalField CoordinateClassSuccessor NormPartialDerivative
  RealMetricBackground RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives TopologicalProductMaps
  NormMetricJointScale NormMetricContinuity RealDilationSlack.
From OpenAI2026aer Require Import BundleCut ContactAction ContactInterval ContactDerivative
  ContactPrimitive InwardDirection InwardRescaling.

From Federer Require Import EuclideanCoordinateTopology.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureSupportUP MeasureSupport CompactCarriedContinuousIntegral RadonMeasureUP MetricSubsetBackground
  SummableRealFunctionUP SummableRealArithmetic.
From OpenAI2026aer Require Import FitMassCurve FitMassAction.
From Federer Require Import MeasureAlmostUP.
From OpenAI2026aer Require Import FitDominated FitMassProfile FitMassTests FitMassStep FitMassComparison.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMassTransport.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom V R^o).
Local Notation D := (@has_real_curve_derivative R).
Local Notation e := (@coordinate_basis R m).

Variables (f : V -> R) (L : V -> H).
Hypothesis test : @aer_fit_mass_profile R m 74 f L.
Variables (Y : metricType R) (mu : set Y -> \bar R) (mass : R) (K : set Y).
Hypotheses (hm : is_measure mu) (hr : is_radon_measure mu) (total : mu setT = mass%:E)
  (compactK : compact K) (carried : mu (~` K) = 0%E).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variable h : Y -> X.
Hypothesis ch : continuous h.
Local Notation g := (@aer_fit_dilation_divergence R m f L).
Variables (U : set Y) (w : Y -> 'I_m -> V) (gap : Y -> R) (theta C cost : R).
Local Notation half := (1/2:R).
Local Notation J := (@aer_fit_mass_test R m f L).
Local Notation dom := (@aer_fit_dominated R Y mu U).
Local Notation error := (fun x => theta+(1+C)*gap x).
Local Notation price := (m%:R*(1+74)*(theta*mass+(1+C)*cost)).
Hypotheses (mp : (0 < m)%N) (full : measure_almost_everywhere mu U)
  (massp : 0 <= mass) (tp : 0 <= theta) (cp : 0 <= C) (dp : 0 <= cost)
  (gp : forall x, U x -> 0 <= gap x) (gd : dom gap cost)
  (bound : forall x, U x -> N (h x) <= 148 ->
    forall i, N (w x i-e i) <= error x)
  (stationary : forall t, half <= t <= 1 ->
    int (fun x => \sum_(i<m) J i (t *: h x) (w x i)) 0).


(** Source for [aer_fit_mass_transport]: blueprint ce:fit.
    Carry the estimate for a unit test from one radius
    to half that radius. The tilt bound on the larger
    cylinder suffices throughout the interval. *)
Theorem aer_fit_mass_transport :
  exists I0 I1, [ /\ int (fun x => f (half*:h x)) I0, int (fun x => f (h x)) I1 &
    `|I1-half^+m*I0| <= price ].
Proof.
have df := aer_fit_mass_class test.
have cf x := @aer_scalar_continuous_at R m setT f x (norm_class_one_zero df) I.
have ct t := @aer_inward_rescaling R m Y (fun _ => t) h (@cst_continuous Y line t) ch.
have value := @compact_carried_continuous_integral_exists R Y mu hm hr mass total
  K compactK carried.
have ca : continuous (fun x : Y => (f (half*:h x) : line))
  by move=> x; exact (continuous_comp (ct half x) (cf _)).
have cb : continuous (fun x : Y => (f (h x) : line))
  by move=> x; exact (continuous_comp (@ch x) (cf _)).
have [a va] := value _ ca.
have [b vb] := value _ cb.
exists a, b; split=> //.
have pp : 0 <= price :=
  mulr_ge0 (mulr_ge0 (ler0n R _) (addr_ge0 ler01 (ler0n R _)))
    (addr_ge0 (mulr_ge0 tp massp) (mulr_ge0 (addr_ge0 ler01 cp) dp)).
apply: (@aer_fit_mass_step R m f L df Y mu mass K hm hr total compactK carried h ch
  a b price mp pp va vb).
move=> t ht.
have cg : continuous (fun x : Y => (g (t*:h x) : line)).
  by move=> x; exact (continuous_comp (ct t x) (@aer_fit_dilation_continuous R m f L df _)).
have [v vi] := value _ cg.
exists v; split=> //.
have closing x (ux : U x) (near : N (t *: h x) <= 74) i :
    N (w x i-e i) <= error x.
  have [lo hi] := andP ht.
  have pos : 0 <= t by lra.
  rewrite inner_normZ (ger0_norm pos) in near.
  have le := ler_wpM2r (inner_norm_nonnegative hB (h x)) lo.
  apply: (@bound x ux _ i); by lra.
exact (@aer_fit_mass_comparison R Y mu U mass m hm total full f L test
  (fun x => t *: h x) w gap theta C cost tp cp gp gd closing v (@stationary t ht) vi).
Qed.
End FitMassTransport.
