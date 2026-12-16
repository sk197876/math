(** OpenAI (2026), Lemma 8.2, blueprint in:new-variables.
    Existence of the local mass and rate integrals. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  FlatPolynomialPositiveDifferential RealExponentialUP RealExponentialSealed
  RealExponentialLaws MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic StieltjesDistributionFunction.
From OpenAI2026aer Require Import RadialKernel RadialDifferentiation.
From Federer Require Import FlatExponentialPowerBound.
From OpenAI2026aer Require Import RadialWeights.
From mathcomp Require Import functions.
From Federer Require Import MeasurePushforward MeasureSubsetIntegral.
From OpenAI2026aer Require Import RateIntegral RealIntegrals MassExcess MassLinear.
From OpenAI2026aer Require Import CutMassRate.
From mathcomp Require Import constructive_ereal normedtype.
From Federer Require Import RealMetricBackground PartialFunctionUP PartialFunctionBasic
  PartialFunctionPreimages MeasureBasic MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  BorelRegularMeasureUP BorelFunctionUP BorelFunctionBasic TopologicalBorel
  MeasurableFunctionUP ContinuousDerivativeMeasurable.
From OpenAI2026aer Require Import RadialIntegrability SignedMassRate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CutMoments.
Variables (R : realType) (X : topologicalType).
Local Notation line := (real_line_metric R).
Variable mu : set X -> \bar R.
Hypotheses (mm : is_measure mu) (br : is_borel_regular_measure mu).
Variable K : set X.
Hypothesis mk : measure_measurable mu K.
Local Notation cut := (aer_restricted_real K).
Local Notation measurable f :=
  (is_measure_measurable_function mu (partial_function_total (f : X -> line))).

(** Source for [aer_cut_measurable]: blueprint in:new-variables,
    eq:in:variables. Extend the squared radius by zero from K. *)
Lemma aer_cut_measurable (f : X -> line) :
  {within K, continuous f} -> measurable (cut f).
Proof.
move=> cf; split.
- by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true.
move=> O oo; rewrite partial_function_total_preimage.
have [Z oz eqn] := (open_subspaceP K _).1 ((continuousP _).1 cf O oo).
have pre : measure_measurable mu ((f @^-1` O) `&` K).
  rewrite -eqn; exact: (measure_measurable_intersection mm
    (borel_regular_borel_measurable mm br (open_borel_set oz)) mk).
case: (pselect (O 0))=> o0.
- have same : cut f @^-1` O = ((f @^-1` O) `&` K) `|` (~` K).
    apply/seteqP; split=> x; rewrite /preimage /aer_restricted_real /=;
      case: asboolP=> kx.
    + by move=> ox; left.
    + by move=> _; right.
    + by move=> [[ox _]|out] //; case: (out kx).
    by move=> _.
  rewrite same; exact: (measure_measurable_union mm pre (measure_measurable_complement mk)).
have same : cut f @^-1` O = ((f @^-1` O) `&` K).
  apply/seteqP; split=> x; rewrite /preimage /aer_restricted_real /=;
    case: asboolP=> kx.
  - by split.
  - by move=> ox; case: (o0 ox).
  - by move=> [].
  by move=> [_ inK]; case: (kx inK).
by rewrite same.
Qed.
(** Source for [aer_cut_mass_moments]: blueprint in:new-variables,
    eq:in:variables. The characteristic function of K is
    summable even if the whole measure is infinite. *)
Theorem aer_cut_mass_moments (p : nat) (t : X -> line) :
  (2 <= p)%N -> (mu K < +oo)%E -> {within K, continuous t} ->
  (forall x, K x -> 0 <= t x) ->
  exists I J, aer_radial_integrals mu p (cut t) (cut (fun _ => 1)) I J.
Proof.
move=> p2 finite ct t0.
have co : {within K, continuous (fun _ : X => (1 : line))}.
  by move=> x; exact: (@cvg_cst _ (1 : R^o) (subspace K) (nbhs x) _).
have sum : summable_real_functions mu (cut (fun _ => 1)).
  apply: (aer_bounded_supported mm mk finite ler01 (aer_cut_measurable co)).
  - by move=> x kx; rewrite /aer_restricted_real (asboolT kx) normr1.
  by move=> x kx; rewrite /aer_restricted_real (asboolF kx).
have pos x : 0 <= cut t x by rewrite /aer_restricted_real; case: asboolP=> //; exact: t0.
apply: (aer_radial_integrals_exist mm p2 pos (aer_cut_measurable ct) _ sum).
by move=> x; rewrite /aer_restricted_real; case: asboolP=> //; exact: ler01.
Qed.
End CutMoments.
