(** OpenAI (2026), Proposition 4.3. Derivatives of the localised
    source and the retained part of the background. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import CoveringFamilyUP MetricClosedBalls RealExponentialUP
  RealExponentialSealed RealExponentialLaws RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP RealPowerContinuity.
From OpenAI2026aer Require Import ExponentialRemainder GaussianKernel GaussianDifferentiation GaussianTail.
From Federer Require Import RealMetricBackground MetricPairDistance NormMetricScaleContinuity
  TopologicalProductMaps RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives LocalRealDerivativeAgreement
  ScalarAbsoluteValueCurve.
From mathcomp Require Import set_interval normedtype.
From OpenAI2026aer Require Import RadialDifferentiation ContactScalar ContactAction
  ContactDerivative ContactSeries ContactRegularDerivative.
Import numFieldTopology.Exports numFieldNormedType.Exports.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  RadonCompactScalarIntegral FunctionLatticeUP CompactSupportFunctionUP
  CompactSupportFunctionLattice MonotoneDaniellIntegralUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactTail ContactProbability ContactRadon
  NearHitGaussian NearHitKernel NearHitAction ContactPotential LocalisationSigned
  TotalVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NearHitSource.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Variables (m : nat) (X Y : metricType R) (x : X) (j : Y -> X).
Variable tau : set Y -> \bar R.
Hypotheses (cy : compact (@setT Y)) (cj : continuous j)
  (mt : is_measure tau) (rt : is_radon_measure tau).
Local Notation B := (radon_value tau).
Local Notation one := (fun _ : Y => (1 : R)).
Local Notation G t := (fun y => @aer_gaussian R X x t m (j y)).
Let act := @aer_contact_radon_action R Y cy tau mt rt.

(** Source for [aer_near_hit_background]: blueprint
    eq:ct:nearhit-bank. The floor is independent of the
    scale. Use the Euclidean Gaussian without the spatial
    cut-off in the retained part of the background. *)
Theorem aer_near_hit_background (e d s : R) :
  0 < s -> exists a, D (fun t => e/4*(B (G t)+d)) s a.
Proof.
move=> sp.
have der := @aer_near_hit_action R m X Y x j B _ cy cj act s sp.
have add := aer_contact_derivative_add der (@aer_contact_constant_derivative R d s).
eexists; exact (real_curve_derivative_product
  (@aer_contact_constant_derivative R (e/4) s) add).
Qed.

Variable A : (Y -> R) -> R.
Variables b C : R.
Hypotheses (aa : @aer_contact_action R Y setT A b) (cn : 0 <= C)
  (dom : forall f : Y -> line, continuous f ->
    `|A f| <= C * B (fun y => `|f y|)).
Variable w : Y -> line.
Hypotheses (cw : continuous w) (wr : forall y, 0 <= w y <= 1).
Local Notation Aw := (fun f : Y -> R => A (fun y => w y * f y)).

(** Source for [aer_near_hit_weighted]: blueprint ct:separated,
    after eq:ct:nearhit-bank. Multiplication by the fixed
    spatial cut-off preserves the domination constant. *)
Lemma aer_near_hit_weighted (f : Y -> line) :
  continuous f -> `|Aw f| <= C * B (fun y => `|f y|).
Proof.
move=> cf.
pose g (y : Y) := w y * f y.
have cg : continuous (g : Y -> line).
  move=> y; exact (@continuousM R Y w f y (@cw y) (cf y)).
have abs (k : Y -> line) (ck : continuous k) :
    continuous (fun y : Y => (`|k y| : line)).
  have norm : continuous (fun t : line => (`|t| : line)) := norm_continuous.
  move=> y; exact (@continuous_comp Y line line k _ y (ck y) (norm _)).
apply: (le_trans (@dom _ cg)); apply: (ler_wpM2l cn).
apply: (monotone_daniell_integral_monotone (radon_value_daniell mt rt)
  (aer_contact_test cy (abs g cg)) (aer_contact_test cy (abs f cf))).
move=> y; have [lo hi] := andP (wr y).
by rewrite /g normrM (ger0_norm lo); exact (ler_piMl (normr_ge0 _) hi).
Qed.

Local Notation K := (C*(@aer_near_hit_factor R m)).

(** Source for [aer_near_hit_source]: blueprint ct:separated,
    after eq:ct:nearhit-bank. Neither the spatial cut-off
    nor the indicator in the far tilt is differentiated. *)
Theorem aer_near_hit_source (W : R -> R) (s : R) :
  0 < s -> B (G (2*s)) <= W (2*s) ->
  exists a, D (fun t => Aw (G t)) s a /\ `|s*a| <= K * W (2*s).
Proof.
move=> sp cmp.
have weight := @aer_localisation_weighted R Y A b w aa cw wr.
have [a [der le]] := @aer_near_hit_action_bound R m X Y x j Aw b cy cj weight tau
  C mt rt aer_near_hit_weighted s cn sp.
exists a; split=> //.
exact (le_trans le (ler_wpM2l
  (mulr_ge0 cn (ltW (@aer_near_hit_factor_positive R m))) cmp)).
Qed.
End NearHitSource.
