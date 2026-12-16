(** OpenAI (2026), Lemma 5.2. The scale derivative of the contact source. *)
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

From OpenAI2026aer Require Import NearHitSource ExcessIntegration ExcessLogIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessSourceRate.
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

(** Source for [aer_excess_signed_rate]: blueprint eq:ex:derivatives.
    Differentiate the two parts at any positive radius. *)
Theorem aer_excess_signed_rate (s : R) :
    0 < s ->
    exists a, D (fun t => S t-H t) s a /\
      `|s*a| <= (C+1)*P*B (G (2*s)).
Proof.
move=> sp.
have [a [da high]] := @aer_near_hit_source R m X Y x j tau cy cj mt rt
  A b C aa cn dom w cw wr (fun t => B (G t)) s sp (lexx _).
have [p [dp pay]] := @aer_near_hit_action_bound R m X Y x j B _ cy cj act
  tau 1 mt rt (@aer_excess_absolute R Y tau cy mt rt) s ler01 sp.
have sum := aer_contact_derivative_add dp (@aer_contact_constant_derivative R d s).
rewrite addr0 in sum.
have dh := real_curve_derivative_scale (e/4) sum.
exists (a-e/4* p); split; first exact (has_real_curve_derivative_subtract da dh).
rewrite mulrBr [s*(e/4* p)]mulrCA.
apply: (le_trans (ler_normB _ _)).
have [ep e1] := andP en.
have le : 0 <= e/4 <= 1 by apply/andP; split; lra.
rewrite (normrM (e/4) (s* p)) (ger0_norm (andP le).1).
apply: (le_trans (lerD high (le_trans (ler_piMl (normr_ge0 _) (andP le).2) pay))).
by rewrite [(C+1)*P]mulrDl mulrDl.
Qed.

(** Source for [aer_excess_rate_size]: blueprint eq:ex:derivatives.
    Only the positive action enters the right side. *)
Theorem aer_excess_rate_size (s : R) :
    0 < s -> 0 <= d -> `|S s-H s| <= (C+1)*(B (G s)+d).
Proof.
move=> sp dn.
have [cg _ _] := @aer_near_hit_kernel_continuous R m X x Y j (fun _ => s)
  cj (@cst_continuous Y line s) (fun _ => sp).
have gp y : 0 <= G s y := ltW (aer_gaussian_positive x m sp _).
have upper := @aer_near_hit_weighted R Y tau cy mt rt A C cn dom w cw wr _ cg.
have eqn : (fun y => `|G s y|) = G s by apply: funext=> y; rewrite ger0_norm //.
rewrite eqn in upper.
have ge := radon_value_nonnegative mt rt (aer_contact_test cy cg) gp.
have [ep e1] := andP en.
have le : 0 <= e/4 <= 1 by apply/andP; split; lra.
have np := addr_ge0 ge dn.
apply: (le_trans (ler_normB _ _)).
rewrite (ger0_norm (mulr_ge0 (andP le).1 np)) mulrDl mul1r.
apply: lerD; last exact (ler_piMl np (andP le).2).
by apply: (le_trans upper); apply: (ler_wpM2l cn); rewrite lerDl.
Qed.

(** Source for [aer_excess_rate_log]: blueprint eq:ex:derivatives.
    The second derivative uses the same fixed cut-off. *)
Theorem aer_excess_rate_log (t : R) :
    exists z, D rate t z /\
      `|z| <= 2* `|rate t| + E t^+2*((C+1)*P*B (G (2*E t))).
Proof.
have [a [der bound]] := aer_excess_signed_rate (real_exponential_positive laws t).
eexists; split; first exact (@aer_excess_log_rate R _ t _ der).
apply: (le_trans (ler_normD _ _)).
rewrite (normrM 2 (rate t)) (normrM (E t^+2) (E t*a))
  (ger0_norm (ler0n R 2)) (ger0_norm (sqr_ge0 _)).
exact (lerD (lexx _) (ler_wpM2l (sqr_ge0 _) bound)).
Qed.
End ExcessSourceRate.
