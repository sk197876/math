(** OpenAI (2026), Lemma 4.1. Continuous dependence of
    the one-dimensional Gaussian and its derivatives on
    location and positive scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  RealCurveDerivativeUP RealCurveDerivativeLaws RealDerivativeContinuity
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  ScalarAbsoluteValueCurve FlatPolynomialPositiveDifferential
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound.
From OpenAI2026aer Require Import ContactScalar.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Factors.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

Local Notation W := (@aer_contact_bell R).
Local Notation G := (@aer_contact_scalar R).
Local Notation U := (@aer_contact_scalar_first R).
Local Notation V := (@aer_contact_scalar_second R).

Section Functions.
Variable X : topologicalType.

Local Lemma mul (f g : X -> line) :
    continuous f -> continuous g -> continuous (fun p => (f p * g p : line)).
Proof.
by move=> cf cg p; exact (@continuousM R X f g p (cf p) (cg p)).
Qed.

Local Lemma square (f : X -> line) :
    continuous f -> continuous (fun p => ((f p)^+2 : line)).
Proof.
move=> cf.
have eq : (fun p => (f p)^+2) = (fun p => f p * f p).
  by apply: funext=> p; rewrite expr2.
by rewrite eq; exact (@mul f f cf cf).
Qed.

(** Source for [aer_contact_factors_continuous]: blueprint ct:new-periodised.
    Each factor is obtained by elementary operations and the
    continuous exponential, with denominators bounded away from
    zero locally. *)
Theorem aer_contact_factors_continuous (x s : X -> line) :
    continuous x -> continuous s -> (forall p, 0 < s p) ->
    continuous (fun p => (G (x p) (s p) : line)) /\
    continuous (fun p => (U (x p) (s p) : line)) /\
    continuous (fun p => (V (x p) (s p) : line)).
Proof.
move=> cx cs sp.
pose inv p : line := (s p)^-1.
pose ratio p : line := x p / s p.
pose bell p : line := W (ratio p).
have ci : continuous inv.
  move=> p; exact (@continuousV R X s p (lt0r_neq0 (sp p)) (cs p)).
have cr : continuous ratio := @mul x inv cx ci.
have cw : continuous bell.
  move=> p; exact (@continuous_comp X line line ratio W p (cr p)
    (@aer_contact_bell_continuous R (ratio p))).
have cg := @mul inv bell ci cw.
split; first exact cg.
split.
- have cn : continuous (fun p => (-ratio p : line)).
    by move=> p; exact (@continuousN R R^o X ratio p (cr p)).
  exact (@mul _ _ (@mul _ inv cn ci) cg).
- have cq : continuous (fun p => ((ratio p)^+2 - 1 : line)).
    move=> p; exact (@continuousB R R^o X (fun p => (ratio p)^+2) (fun _ => 1)
      p (@square ratio cr p) (@cst_continuous X line 1 p)).
  exact (@mul _ _ (@mul _ _ cq (@square inv ci)) cg).
Qed.
End Functions.

(** Source for [aer_contact_clipped_factors]: blueprint ct:new-periodised.
    Clipping at a/2 gives a global continuous extension on
    which the spatial derivative identities continue to hold. *)
Lemma aer_contact_clipped_factors (a : R) :
    0 < a ->
    continuous (fun p : line * line => (G p.1 (Num.max (a/2) p.2) : line)) /\
    continuous (fun p : line * line => (U p.1 (Num.max (a/2) p.2) : line)) /\
    continuous (fun p : line * line => (V p.1 (Num.max (a/2) p.2) : line)).
Proof.
move=> ap.
apply: (@aer_contact_factors_continuous (line * line)%type fst
  (fun p => Num.max (a/2) p.2) (@first_projection_continuous line line)).
- move=> p; exact (@continuous_max R (line * line)%type (fun _ => a/2) snd p
    (@cst_continuous (line * line)%type line (a/2) p)
    (@second_projection_continuous line line p)).
- move=> p; by rewrite lt_max divr_gt0 ?ltr0n.
Qed.

(** Source for [aer_contact_scalar_scale]: blueprint ct:new-periodised.
    The scalar Gaussian has degree minus one under simultaneous
    positive dilation of position and scale. *)
Lemma aer_contact_scalar_scale (d x s : R) :
    0 < d -> G (d*x) (d*s) = d^-1 * G x s.
Proof.
move=> dp.
have eq : d*x/(d*s) = x/s.
  by rewrite invfM mulrA [d*x]mulrC mulfK // gt_eqF.
by rewrite /G eq invfM mulrA.
Qed.
End Factors.
