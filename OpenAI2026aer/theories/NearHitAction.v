(** OpenAI (2026), Proposition 4.3. Differentiating a fixed signed
    source at a positive scale. *)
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
  NearHitGaussian NearHitKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NearHitAction.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Variables (m : nat) (X Y : metricType R) (x : X) (j : Y -> X).
Variables (A : (Y -> R) -> R) (b : R).
Local Notation G t := (fun y => @aer_gaussian R X x t m (j y)).
Local Notation rate t := (fun y => @aer_gaussian_rate R X x m t (j y)).
Local Notation floor := (@aer_contact_floor R).
Hypotheses (cy : compact (@setT Y)) (cj : continuous j)
  (act : @aer_contact_action R Y setT A b).

(** Source for [aer_near_hit_action]: blueprint ct:separated,
    after eq:ct:nearhit-bank. Differentiation uses linearity
    only on continuous functions on the compact set. *)
Theorem aer_near_hit_action (s : R) :
    0 < s -> D (fun t => A (G t)) s (A (rate s)/s).
Proof.
move=> sp.
pose k (z : Y * line) := j z.1.
pose u (z : Y * line) : line := floor s z.2.
have ck : continuous k.
  move=> z; exact (@continuous_comp (Y * line)%type Y X fst j z
    (@first_projection_continuous Y line z) (@cj z.1)).
have cu : continuous u.
  move=> z; exact (@continuous_max R (Y * line)%type (fun _ => s/2) snd z
    (@cst_continuous (Y * line)%type line (s/2) z)
    (@second_projection_continuous Y line z)).
have up z : 0 < u z by rewrite /u /floor lt_max divr_gt0.
have [cg cr cd] :=
  @aer_near_hit_kernel_continuous R m X x (Y * line)%type k u ck cu up.
pose f (z : Y * line) := (G (u z) z.1 : line).
pose g (z : Y * line) := (rate (u z) z.1/u z : line).
have hp : 0 < s/2 by rewrite divr_gt0.
have gt t (h : `|t-s| < s/2) : s/2 < t.
  rewrite ltr_norml in h; have := (andP h).1; lra.
have der (y : Y) (t : R) (_ : setT y) (h : `|t-s| < s/2) :
    D (fun v => f (y,v)) t (g (y,t)).
  have ht := gt _ h.
  rewrite /g /u /= /floor (max_r (ltW ht)).
  exact (@aer_contact_floor_derivative R s (fun v => G v y) t _ ht
    (@aer_near_hit_kernel_derivative R m X x (j y) t (lt_trans hp ht))).
have ds := @aer_contact_action_derivative R Y setT A b act f g s (s/2) cy cg cd hp der.
have eqn : A (fun y => g (y,s)) = A (rate s)/s.
  have ss : s/2 <= s by lra.
  have h := @aer_contact_fibre R Y line _ s cr.
  change (continuous (fun y => (rate (floor s s) y : line))) in h.
  rewrite /floor (max_r ss) in h.
  have same : (fun y => g (y,s)) = (fun y => s^-1 * rate s y).
    by apply: funext=> y; rewrite /g /u /= /floor (max_r ss) mulrC.
  by rewrite same (@aer_contact_action_scale R Y setT _ _ act _ _ h) mulrC.
rewrite eqn in ds.
apply: (@real_derivative_neighbourhood_agreement R _ _ s (s/2) _ hp _ ds).
by move=> t h; rewrite /f /u /= /floor (max_r (ltW (gt t h))).
Qed.

Variables (tau : set Y -> \bar R) (C : R).
Local Notation B := (radon_value tau).
Local Notation p := (@aer_near_hit_factor R m).
Hypotheses (mt : is_measure tau) (rt : is_radon_measure tau)
  (dom : forall f : Y -> line, continuous f -> `|A f| <= C * B (fun y => `|f y|)).

(** Source for [aer_near_hit_action_bound]: blueprint
    ct:separated, after eq:ct:nearhit-bank. The bound involves
    the positive measure at the doubled scale. *)
Theorem aer_near_hit_action_bound (s : R) :
    0 <= C -> 0 < s -> exists d, D (fun t => A (G t)) s d /\
      `|s*d| <= C* p*B (G (2*s)).
Proof.
move=> cn sp.
exists (A (rate s)/s); split; first exact (aer_near_hit_action sp).
rewrite [s * _]mulrC divfK ?gt_eqF // -mulrA.
have cont t (ht : 0 < t) :=
  @aer_near_hit_kernel_continuous R m X x Y j (fun _ => t)
    cj (@cst_continuous Y line t) (fun _ => ht).
have cr : continuous (rate s : Y -> line).
  by have [_ h _] := cont s sp.
have ct : continuous (G (2*s) : Y -> line).
  by have [h _ _] := cont _ (mulr_gt0 (ltr0n R 2) sp).
have ca : continuous (fun y : Y => (`|rate s y| : line)).
  have norm : continuous (fun t : line => (`|t| : line)) := norm_continuous.
  move=> y; exact (@continuous_comp Y line line (rate s) _ y (cr y) (norm _)).
have cp : continuous (fun y => (p * G (2*s) y : line)).
  move=> y; exact (@continuousM R Y (fun _ => p) (G (2*s)) y
    (@cst_continuous Y line p y) (ct y)).
apply: (le_trans (@dom _ cr)); apply: (ler_wpM2l cn).
rewrite -(@radon_value_scale R Y tau p _ mt rt (aer_contact_test cy ct)).
apply: (monotone_daniell_integral_monotone (radon_value_daniell mt rt)
  (aer_contact_test cy ca) (aer_contact_test cy cp)).
by move=> y; exact (@aer_near_hit_scale_bound R m X x s sp (j y)).
Qed.
End NearHitAction.
