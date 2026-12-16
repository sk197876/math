(** OpenAI (2026), Proposition 4.3. Joint continuity and ordinary
    scale derivative of the Euclidean kernel. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NearHitKernel.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Variables (m : nat) (X : metricType R) (x : X).
Local Notation G t := (@aer_gaussian R X x t m).
Local Notation rate := (@aer_gaussian_rate R X x m).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (@real_power R (2*pi) (-(m%:R/2))).

(** Source for [aer_near_hit_kernel_derivative]: blueprint
    ct:separated, after eq:ct:nearhit-bank. *)
Lemma aer_near_hit_kernel_derivative (y : X) (s : R) :
  0 < s -> D (fun t => G t y) s (rate s y/s).
Proof.
move=> sp.
pose r := (mdist x y)^+2.
pose I t := E (-r*t).
pose J t := r * I t.
have dI t : D I t (-J t).
  by rewrite /J -mulNr; exact (aer_inward_exponential_derivative (-r) t).
have der := @aer_gaussian_product_derivative R m I J s sp (dI _).
have eqn t : G t y = Z * (t^+m)^-1 * I (2^-1*(t^+2)^-1).
  by rewrite aer_gaussian_laplace /I /r mulNr [((mdist x y)^+2)*_]mulrC.
have eqf : (fun t => G t y) = (fun t => Z * (t^+m)^-1 * I (2^-1*(t^+2)^-1)).
  by apply: funext=> t; rewrite eqn.
rewrite eqf /rate eqn exprMn exprVn.
have eqd : ((mdist x y)^+2 * (s^+2)^-1 - m%:R) *
      (Z * (s^+m)^-1 * I (2^-1*(s^+2)^-1)) =
    Z * (s^+m)^-1 * ((s^+2)^-1*J (2^-1*(s^+2)^-1) - m%:R*I (2^-1*(s^+2)^-1)).
  by rewrite /J /r; ring.
by rewrite eqd.
Qed.

Variable Y : topologicalType.
Local Lemma prod (f g : Y -> line) :
    continuous f -> continuous g -> continuous (fun p => (f p * g p : line)).
Proof.
by move=> cf cg p; exact (@continuousM R Y f g p (cf p) (cg p)).
Qed.

Local Lemma power (f : Y -> line) k :
    continuous f -> continuous (fun p => ((f p)^+k : line)).
Proof.
move=> cf; elim: k=> [|k ih].
- have e : (fun p => (f p)^+0) = (fun _ : Y => 1%R).
    by apply: funext=> p; rewrite expr0.
  by rewrite e; exact: cst_continuous.
have e : (fun p => (f p)^+k.+1) = (fun p => f p * (f p)^+k).
  by apply: funext=> p; rewrite exprS.
by rewrite e; exact (@prod _ _ cf ih).
Qed.

(** Source for [aer_near_hit_kernel_continuous]: blueprint
    ct:separated, after eq:ct:nearhit-bank. Continuous
    positive scales allow an extension below the interval
    used in the comparison. *)
Theorem aer_near_hit_kernel_continuous (j : Y -> X) (s : Y -> line) :
    continuous j -> continuous s -> (forall y, 0 < s y) ->
    [ /\ continuous (fun y => (G (s y) (j y) : line)),
      continuous (fun y => (rate (s y) (j y) : line)) &
      continuous (fun y => (rate (s y) (j y) / s y : line)) ].
Proof.
move=> cj cs sp.
have cd : continuous (fun z : X => (mdist x z : line)).
  apply: (@metric_fixed_lipschitz_continuous R X line _ 1)=> // a b.
  change (is_true (`|mdist x a-mdist x b| <= 1 * mdist a b)).
  rewrite mul1r; have h := metric_pair_distance_change_bound x a x b.
  by rewrite mdistxx add0r in h.
have cr : continuous (fun y : Y => (mdist x (j y) : line)).
  move=> y; exact (@continuous_comp Y X line j _ y (cj y) (cd _)).
have ci : continuous (fun y => ((s y)^-1 : line)).
  by move=> y; exact (@continuousV R Y s y (lt0r_neq0 (sp y)) (cs y)).
have cp : continuous (fun y => (((s y)^+m)^-1 : line)).
  move=> y; exact (@continuousV R Y (fun y => (s y)^+m) y
    (lt0r_neq0 (exprn_gt0 m (sp y))) (@power s m cs y)).
pose r y := mdist x (j y)/s y.
have cq : continuous (r : Y -> line) := @prod _ _ cr ci.
have cb : continuous (fun y => (@aer_contact_bell R (r y) : line)).
  move=> y; exact (@continuous_comp Y line line r _ y (cq y)
    (@aer_contact_bell_continuous R (r y))).
have cg : continuous (fun y => (G (s y) (j y) : line)).
  exact (@prod _ _ (@prod _ _ (@cst_continuous Y line Z) cp) cb).
have ce : continuous (fun y => ((r y)^+2 - m%:R : line)).
  move=> y; exact (@continuousB R R^o Y (fun y => (r y)^+2) (fun _ => m%:R)
    y (@power r 2 cq y) (@cst_continuous Y line m%:R y)).
have cv := @prod _ _ ce cg.
split=> //; exact (@prod _ _ cv ci).
Qed.
End NearHitKernel.
