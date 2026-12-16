(** OpenAI (2026), Lemma 5.2. The first two logarithmic derivatives. *)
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

From OpenAI2026aer Require Import NearHitSource ExcessIntegration ExcessLogIntegral
  ExcessSourceRate ExcessGrowthRate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessRateLaw.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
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

Variables (A : (Y -> R) -> R) (b C : R) (w : Y -> line).
Hypotheses (aa : @aer_contact_action R Y setT A b) (cn : 0 <= C)
  (dom : forall f : Y -> line, continuous f ->
    `|A f| <= C * B (fun y => `|f y|))
  (cw : continuous w) (wr : forall y, 0 <= w y <= 1).
Variables e d : R.
Local Notation P := (@aer_near_hit_factor R m).
Local Notation S := (fun t => A (fun y => w y * G t y)).
Local Notation H := (fun t => e/4*(B (G t)+d)).
Local Notation rate := (fun t => E t^+2 * (S (E t) - H (E t))).
Hypothesis en : 0 <= e <= 1.

Variables (T : R) (F : R -> R).
Hypotheses (dt : d = E (-T))
  (major : forall s, 0 < s -> 0 <= B (G s) <= F s).
Local Notation M := ((C+1)*(1+P)).
Local Notation W := (fun t => E t^+2 * F (E t)).

(** Source for [aer_excess_rate_first]: blueprint eq:ex:derivatives.
    The positive measure may occur in the majorant with
    its periodised kernel. *)
Lemma aer_excess_rate_first t : `|rate t| <= M*(W t+E (2*t-T)).
Proof.
have sp := real_exponential_positive laws t.
have dp : 0 < d by rewrite dt; exact (real_exponential_positive laws _).
have pp := @aer_near_hit_factor_positive R m.
have cp : 0 <= C+1 by move: cn; lra.
have cM : C+1 <= M := ler_peMr cp (ltac:(by rewrite lerDl (ltW pp)) : 1 <= 1+P).
have [pos high] := andP (@major (E t) sp).
have size := @aer_excess_rate_size R m X Y x j tau cy cj mt rt
  A C w cn dom cw wr e d en _ sp (ltW dp).
have eqn : E (2*t-T) = E t^+2*d.
  by rewrite dt expr2 -!(real_exponential_add laws); congr (E _); ring.
rewrite normrM (ger0_norm (sqr_ge0 _)) eqn -mulrDr mulrCA.
apply: (ler_wpM2l (sqr_ge0 _)).
exact (le_trans size (ler_pM cp (addr_ge0 pos (ltW dp)) cM
  (lerD high (lexx _)))).
Qed.

(** Source for [aer_excess_rate_second]: blueprint eq:ex:derivatives.
    The larger Gaussian is evaluated exactly one doubling
    later in the logarithmic variable. *)
Lemma aer_excess_rate_second t :
    exists z, D rate t z /\ `|z| <= 2* `|rate t| + M*W (t+L 2).
Proof.
have sp := real_exponential_positive laws t.
have pp := @aer_near_hit_factor_positive R m.
have cp : 0 <= C+1 by move: cn; lra.
have cM : (C+1)*P <= M by apply: (ler_wpM2l cp); rewrite lerDr ler01.
have mp := mulr_ge0 cp (ltW pp).
have two : 0 < (2:R) by rewrite ltr0n.
have [pos high] := andP (@major _ (mulr_gt0 two sp)).
have [z [der size]] := @aer_excess_rate_log R m X Y x j tau cy cj mt rt
  A b C w aa cn dom cw wr e d en t.
exists z; split=> //.
apply: (le_trans size); rewrite lerD2l (real_exponential_add laws)
  (real_exponential_logarithm laws two) [E t*2]mulrC [M*(_*_) ]mulrCA.
have le : E t^+2 <= (2*E t)^+2.
  exact (lerXn2r 2 (ltW sp) (ltW (mulr_gt0 two sp)) (ler_peMl (ltW sp) (ler1n R 2))).
exact (ler_pM (sqr_ge0 _) (mulr_ge0 mp pos) le (ler_pM mp pos cM high)).
Qed.

(** Source for [aer_excess_rate]: blueprint eq:ex:derivatives. *)
Theorem aer_excess_rate :
    exists g, forall a b0, @aer_excess_rate_law R a b0 T M W rate g.
Proof.
have [g spec] := choice aer_excess_rate_second.
exists g=> a b0 u _ _.
have [der size] := spec u.
by split=> //; exact (aer_excess_rate_first u).
Qed.
End ExcessRateLaw.
