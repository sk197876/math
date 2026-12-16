(** OpenAI (2026), Lemma 4.1. Construct the periodised
    heat kernel in one spatial dimension. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  MetricProductBackground RealCurveDerivativeUP RealCurveDerivativeLaws
  RealDerivativeContinuity RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  ScalarAbsoluteValueCurve FlatPolynomialPositiveDifferential
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound.
From OpenAI2026aer Require Import ContactSeries ContactSeriesDerivative
  ContactTail ContactPotential ContactRegular
  ContactAction ContactScalar ContactFactors ContactDecay ContactRegularDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Line.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation Y := (metric_product [the metricType R of line]
  [the metricType R of line]).
Local Notation box := (@aer_contact_box R).
Variables a l : R.
Local Notation part := (@aer_contact_partial R a l).
Local Notation floor := (@aer_contact_floor R a).
Local Notation per := (@aer_contact_periodisation R a l).
Local Notation W := (@aer_contact_bell R).
Local Notation G := (@aer_contact_scalar R).
Local Notation U := (@aer_contact_scalar_first R).
Local Notation V := (@aer_contact_scalar_second R).

(** Source for [aer_contact_line_heat]: blueprint ct:new-periodised.
    The kernel and its spatial derivatives are limits of
    symmetric partial sums. The scale derivative is needed
    only at scales at least a. *)
Record aer_contact_line_heat (f p q : line * line -> line) : Prop := {
  (** Source for [aer_contact_line_limit]: ct:new-periodised. *)
  aer_contact_line_limit : per G f;
  (** Source for [aer_contact_line_first_limit]: ct:new-periodised. *)
  aer_contact_line_first_limit : per U p;
  (** Source for [aer_contact_line_second_limit]: ct:new-periodised. *)
  aer_contact_line_second_limit : per V q;
  (** Source for [aer_contact_line_continuous]: ct:new-periodised. *)
  aer_contact_line_continuous : continuous f;
  (** Source for [aer_contact_line_first]: ct:new-periodised. *)
  aer_contact_line_first : continuous p;
  (** Source for [aer_contact_line_second]: ct:new-periodised. *)
  aer_contact_line_second : continuous q;
  (** Source for [aer_contact_line_dx]: ct:new-periodised. *)
  aer_contact_line_dx : forall x s, D (fun t => f (t,s)) x (p (x,s));
  (** Source for [aer_contact_line_dxx]: ct:new-periodised. *)
  aer_contact_line_dxx : forall x s, D (fun t => p (t,s)) x (q (x,s));
  (** Source for [aer_contact_line_dt]: ct:new-periodised. *)
  aer_contact_line_dt : forall x s, a <= s ->
    D (fun t => f (x,t)) s (s * q (x,s))
}.

(** Source for [aer_contact_line_exists]: blueprint ct:new-periodised.
    Apply local uniform convergence to all three series and
    pass the derivative identities to the limits. *)
Theorem aer_contact_line_exists :
    0 < a -> 0 < l -> exists f p q, aer_contact_line_heat f p q.
Proof.
move=> ap lp.
have [f uf] := @aer_contact_periodisation_exists R a l ap G lp
  (@aer_contact_scalar_decay R).
have [p up] := @aer_contact_periodisation_exists R a l ap U lp
  (@aer_contact_first_decay R).
have [q uq] := @aer_contact_periodisation_exists R a l ap V lp
  (@aer_contact_second_decay R).
have [cG [cU cV]] := @aer_contact_clipped_factors R a ap.
have cf := @aer_contact_periodisation_continuous R a l ap G f uf cG.
have cp := @aer_contact_periodisation_continuous R a l ap U p up cU.
have cq := @aer_contact_periodisation_continuous R a l ap V q uq cV.
exists f, p, q.
constructor.
- exact uf.
- exact up.
- exact uq.
- exact cf.
- exact cp.
- exact cq.
- exact (@aer_contact_periodisation_dx R a l ap G U f p uf up cp
    (@aer_contact_scalar_dx R)).
- exact (@aer_contact_periodisation_dx R a l ap U V p q up uq cq
    (@aer_contact_scalar_dxx R)).
- exact (@aer_contact_periodisation_dt R a l ap G V f q uf uq cq
    (@aer_contact_scalar_dt R)).
Qed.
End Line.
