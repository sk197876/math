(** OpenAI (2026), Lemma 7.1. The change of a mass test between consecutive scales *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMassStep.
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
Hypothesis df : is_norm_class_one_field N abs setT f L.
Variables (Y : metricType R) (mu : set Y -> \bar R) (mass : R) (K : set Y).
Hypotheses (hm : is_measure mu) (hr : is_radon_measure mu) (total : mu setT = mass%:E)
  (compactK : compact K) (carried : mu (~` K) = 0%E).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variable h : Y -> X.
Hypothesis ch : continuous h.
Local Notation g := (@aer_fit_dilation_divergence R m f L).
Local Notation F := (fun p : Y * line => (p.2^+m*f (p.2*:h p.1) : line)).
Local Notation G := (fun p : Y * line => (p.2^+m.-1*g (p.2*:h p.1) : line)).
Local Notation half := (1/2:R).


(** Source for [aer_fit_mass_step]: blueprint ce:fit.
    The parameter runs from one half to one. The
    derivative contains the horizontal divergence and
    a power of the parameter bounded by one. *)
Theorem aer_fit_mass_step (I0 I1 M : R) :
  (0 < m)%N -> 0 <= M ->
  int (fun x => f (half*:h x)) I0 -> int (fun x => f (h x)) I1 ->
  (forall t, half <= t <= 1 ->
    exists y, int (fun x => g (t*:h x)) y /\ `|y| <= M) ->
  `|I1-half^+m*I0| <= M.
Proof.
move=> mp pos i0 i1 bound.
have [cf cg] := @aer_fit_dilation_family R m f L df Y h ch.
have der (x : Y) t : D (fun s => F (x,s)) t (G (x,t)).
  exact (@aer_fit_dilation_derivative R m f L df (h x) t mp).
have hp : 0 < half by rewrite divr_gt0.
have one : half <= 1 by lra.
have bd t (ht : half <= t <= 1) :
    exists y, int (fun x => G (x,t)) y /\ `|y| <= M.
  have [y [value le]] := bound t ht.
  have [lo hi] := andP ht.
  have tp := le_trans (ltW hp) lo.
  have pow n : t^+n <= 1.
    elim: n=> [|n ih]; first by rewrite expr0.
    rewrite exprS; apply: le_trans (ler_wpM2l tp ih) _; by rewrite mulr1.
  exists (t^+m.-1*y); split; first exact (real_total_integral_scale hm (t^+m.-1) value).
  rewrite normrM (ger0_norm (exprn_ge0 _ tp)).
  apply: le_trans (ler_wpM2r (normr_ge0 _) (pow m.-1)) _; by rewrite mul1r.
have [a [b [va vb final]]] := @aer_fit_mass_change R Y mu mass K hm hr total
  compactK carried F G cf cg der half 1 M one bd.
have same : (fun x => F (x,1)) = (fun x => f (h x))
  by apply: funext=> x; rewrite /F /= expr1n scale1r mul1r.
rewrite same in vb.
have eq0 := EFin_inj (measure_integral_unique va (real_total_integral_scale hm (half^+m) i0)).
have eq1 := EFin_inj (measure_integral_unique vb i1).
rewrite -eq0 -eq1; apply: le_trans final _.
by rewrite mulrBr mulr1 lerBlDr lerDl mulr_ge0 // ltW.
Qed.
End FitMassStep.
