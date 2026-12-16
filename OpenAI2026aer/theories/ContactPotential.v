(** OpenAI (2026), Lemma 4.1. We fix a finite upper
    scale T and use the potential with that upper endpoint.
    Its increments are independent of T. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve CurveArcLength
  StieltjesIntegral StieltjesMonotone LebesgueContinuousDegenerateIntegral
  RealSegmentIntegralDifference SummableRealFunctionUP MeasureSubsetIntegral
  LebesgueScalarMeasure TopologicalProductMaps.
From OpenAI2026aer Require Import InwardCalculus ContactAction ContactInterval
  ContactPrimitive ContactPrimitiveContinuous ContactDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Potential.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation I := (@aer_contact_integral R).

(** Source for [aer_contact_clip_derivative]: blueprint ct:contact.
    Replacing negative arguments by zero leaves derivatives
    at positive arguments unchanged. *)
Lemma aer_contact_clip_derivative (f : R -> R) (s d : R) :
    0 < s -> D f s d -> D (fun t => f (Num.max 0 t)) s d.
Proof.
move=> sp df e ep.
have [r [rp close]] := df e ep.
exists (Num.min r s); split; first by rewrite lt_min rp sp.
move=> h /andP[hp]; rewrite lt_min=> /andP[hr hs].
have ph : 0 <= s+h by rewrite ltr_norml in hs; have := (andP hs).1; lra.
rewrite (max_r ph) (max_r (ltW sp)); apply: close; by rewrite hp hr.
Qed.

(** Source for [aer_contact_constant_derivative]: blueprint ct:contact.
    A term independent of the scale has derivative zero. *)
Lemma aer_contact_constant_derivative (c s : R) :
    D (fun _ => c) s 0.
Proof.
move=> e ep; exists 1; split; first exact: ltr01.
by move=> h _; rewrite subrr mul0r subrr normr0.
Qed.

Variable X : topologicalType.
Variable k : X * line -> line.

(** Source for [aer_contact_density]: blueprint eq:ct:potential-derivative.
    The factor v converts v² d log v to v dv. *)
Definition aer_contact_density (p : line * X) : line :=
  p.1 * k (p.2,p.1).

(** Source for [aer_contact_potential]: blueprint ct:contact.
    Subtract primitives from zero so that the same expression
    is continuous in the whole product. *)
Definition aer_contact_potential (T : R) (p : X * line) : line :=
  I 0 T (fun v => v * k (p.1,v)) -
  I 0 (Num.max 0 p.2) (fun v => v * k (p.1,v)).

Local Notation P := aer_contact_potential.
Local Notation F := aer_contact_density.
Hypothesis ck : continuous k.

(** Source for [aer_contact_density_continuous]: blueprint ct:contact.
    Continuity is preserved by multiplication by the scale. *)
Lemma aer_contact_density_continuous : continuous F.
Proof.
have swap : continuous (fun p : line * X => (p.2,p.1)).
  apply: topological_pair_continuous; first exact: second_projection_continuous.
  exact: first_projection_continuous.
move=> p; apply: (@continuousM R (line * X)%type fst
  (fun t => k (t.2,t.1)) p); first exact: first_projection_continuous.
exact (@continuous_comp _ _ _ (fun t => (t.2,t.1)) k p (swap p)
  (@ck (p.2,p.1))).
Qed.

(** Source for [aer_contact_density_section]: blueprint ct:contact.
    Each vertical section is a continuous integrand. *)
Lemma aer_contact_density_section x :
    continuous (fun v : line => (v * k (x,v) : line)).
Proof.
exact (@aer_contact_fibre R line X F x aer_contact_density_continuous).
Qed.

(** Source for [aer_contact_potential_continuous]: blueprint ct:contact.
    The finite potential is jointly continuous. *)
Theorem aer_contact_potential_continuous (T : R) :
    0 <= T -> continuous (P T).
Proof.
move=> tp.
have cf := aer_contact_density_continuous.
have c1 := @aer_contact_action_continuous R line _ _ _
  (@aer_contact_interval_action R 0 T tp) X F (@segment_compact R 0 T) cf.
have c2 := @aer_contact_primitive_continuous R X F cf.
move=> p; apply: (@continuousB R R^o (X * line)%type
  (fun q => I 0 T (fun v => F (v,q.1)))
  (fun q => I 0 (Num.max 0 q.2) (fun v => F (v,q.1))) p).
- exact (@continuous_comp _ _ _ fst (fun x => (I 0 T
    (fun v => F (v,x)) : line)) p (@first_projection_continuous X line p)
    (c1 p.1)).
- exact: c2.
Qed.

(** Source for [aer_contact_potential_time]: blueprint ct:contact.
    The scale derivative involves only the lower endpoint. *)
Lemma aer_contact_potential_time (T : R) x (s : R) :
    0 < s -> D (fun t => P T (x,t)) s (-(s * k (x,s))).
Proof.
move=> sp.
pose f v := v * k (x,v).
have h := @aer_contact_primitive_derivative R f s
  (@aer_contact_density_section x) sp.
have d := @aer_contact_clip_derivative (fun t => I 0 t f) s (f s) sp h.
have h' := has_real_curve_derivative_subtract
  (aer_contact_constant_derivative (I 0 T f) s) d.
by rewrite sub0r in h'.
Qed.

(** Source for [aer_contact_potential_formula]: blueprint ct:contact.
    On a positive strip below T the potential is the integral
    from the current scale to T. *)
Lemma aer_contact_potential_formula (T : R) x (s : R) :
    0 <= s -> s <= T ->
    P T (x,s) = I s T (fun v => v * k (x,v)).
Proof.
move=> sp st.
rewrite /P /= (max_r sp).
have h := @aer_contact_integral_cat R 0 s T _ sp st
  (@aer_contact_density_section x).
by rewrite -h [I 0 s _ + _]addrC addrK.
Qed.
End Potential.
