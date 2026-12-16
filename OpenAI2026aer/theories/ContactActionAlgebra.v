(** OpenAI (2026), Lemma 4.1. Integration of finite sums
    and of functions lifted by a continuous map. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  CompactSectionUniform RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import InwardCalculus ContactAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Action.
Variable R : realType.
Variable X : topologicalType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Variable K : set X.
Variable A : (X -> R) -> R.
Variable b : R.
Hypothesis act : @aer_contact_action R X K A b.

(** Source for [aer_contact_action_constant]: blueprint ct:contact.
    A constant integrates to its value times the mass. *)
Lemma aer_contact_action_constant (c : R) :
    A (fun _ => c) = c * A (fun _ => 1).
Proof.
have one : continuous (fun _ : X => (1 : line)) by move=> x; exact: cvg_cst.
have eq : (fun _ : X => c) = (fun _ => c * 1).
  by apply: funext=> x; rewrite mulr1.
by rewrite eq (@aer_contact_action_scale R X K A b act c _ one).
Qed.

(** Source for [aer_contact_action_sum]: blueprint ct:contact.
    Integration commutes with the finite sum defining the Laplacian. *)
Lemma aer_contact_action_sum n (f : 'I_n -> X -> line) :
    (forall i, continuous (f i)) ->
    A (fun x => \sum_i f i x) = \sum_i A (f i).
Proof.
elim: n f=> [|n ih] f cf.
- have eq : (fun x => \sum_i f i x) = (fun _ : X => 0).
    by apply: funext=> x; rewrite big_ord0.
  by rewrite eq aer_contact_action_constant mul0r big_ord0.
pose g (j : 'I_n) := f (lift ord0 j).
have eq : (fun x => \sum_i f i x) =
    (fun x => f ord0 x + \sum_j g j x).
  by apply: funext=> x; rewrite big_ord_recl.
have ct : continuous (fun x => (\sum_j g j x : R^o)).
  apply: continuous_big; first exact: add_continuous.
  move=> i _; exact: cf.
rewrite eq (@aer_contact_action_add R X K A b act _ _ (cf ord0) ct).
by rewrite (ih g (fun i => cf _)) [RHS]big_ord_recl.
Qed.

(** Source for [aer_contact_action_push]: blueprint ct:new-projection.
    Pulling back tests by a continuous map gives the same
    bound for the image functional. *)
Lemma aer_contact_action_push (Y : topologicalType) (p : X -> Y) :
    continuous p -> @aer_contact_action R Y setT
      (fun f => A (fun x => f (p x))) b.
Proof.
move=> cp.
have co (f : Y -> line) : continuous f -> continuous (fun x => f (p x)).
  move=> cf x; exact (@continuous_comp X Y line p f x (cp x) (cf (p x))).
constructor; first exact: aer_contact_action_norm act.
- move=> f g cf cg.
  exact (@aer_contact_action_add R X K A b act _ _ (co _ cf) (co _ cg)).
- move=> c f cf.
  exact (@aer_contact_action_scale R X K A b act c _ (co _ cf)).
- move=> f e cf ep le.
  apply: (@aer_contact_action_bound R X K A b act _ e (co _ cf) ep).
  move=> x _; exact: le _ I.
Qed.
End Action.
