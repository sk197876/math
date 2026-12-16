(** OpenAI (2026), Lemma 4.1. Continuous linear functionals
    used for integration against a signed measure and for
    integration in the scale variable. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  CompactSectionUniform RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import InwardCalculus.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Action.
Variable R : realType.
Variable X : topologicalType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Variable K : set X.
Variable A : (X -> R) -> R.
Variable b : R.

(** Source for [aer_contact_action]: blueprint ct:new-weak-uniform.
    The bound concerns the restriction to K. In applications K
    is the support of a finite measure or a closed interval. *)
Record aer_contact_action : Prop := {
  (** Source for [aer_contact_action_norm]: ct:new-weak-uniform. *)
  aer_contact_action_norm : 0 <= b;
  (** Source for [aer_contact_action_add]: ct:new-weak-uniform. *)
  aer_contact_action_add : forall f g : X -> line,
    continuous f -> continuous g ->
    A (fun x => f x + g x) = A f + A g;
  (** Source for [aer_contact_action_scale]: ct:new-weak-uniform. *)
  aer_contact_action_scale : forall (a : R) (f : X -> line),
    continuous f -> A (fun x => a * f x) = a * A f;
  (** Source for [aer_contact_action_bound]: ct:new-weak-uniform. *)
  aer_contact_action_bound : forall (f : X -> line) (e : R),
    continuous f -> 0 <= e -> (forall x, K x -> `|f x| <= e) ->
    `|A f| <= b * e
}.

Hypothesis act : aer_contact_action.

(** Source for [aer_contact_action_sub]: blueprint ct:new-weak-uniform.
    Differences of continuous functions pass through the functional. *)
Lemma aer_contact_action_sub (f g : X -> line) :
    continuous f -> continuous g -> A (fun x => f x - g x) = A f - A g.
Proof.
move=> cf cg.
have cm : continuous (fun x => (-1 * g x : line)).
  move=> x; apply: (@continuousM R X (fun _ => -1) g x);
    last exact: cg.
  exact: cvg_cst.
have eq : (fun x => f x - g x) = (fun x => f x + -1 * g x).
  by apply: funext=> x; rewrite mulN1r.
by rewrite eq (@aer_contact_action_add act _ _ cf cm)
  (@aer_contact_action_scale act _ _ cg) mulN1r.
Qed.

(** Source for [aer_contact_action_diff_bound]: blueprint ct:new-weak-uniform.
    A uniform error on K gives an error at most b times as large
    on application of the functional. *)
Lemma aer_contact_action_diff_bound (f g : X -> line) (e : R) :
    continuous f -> continuous g -> 0 <= e ->
    (forall x, K x -> `|f x - g x| <= e) -> `|A f - A g| <= b * e.
Proof.
move=> cf cg ep err.
rewrite -(aer_contact_action_sub cf cg).
apply: (@aer_contact_action_bound act _ e _ ep err).
by move=> x; exact: (@continuousB R R^o X f g x (cf x) (cg x)).
Qed.

Variable Y : topologicalType.

(** Source for [aer_contact_fibre]: blueprint ct:new-weak-uniform.
    The restriction of a continuous function to a fibre is continuous. *)
Lemma aer_contact_fibre (f : X * Y -> line) y :
    continuous f -> continuous (fun x => f (x,y)).
Proof.
move=> cf.
have cv : continuous (fun x : X => (x,y)).
  apply: topological_pair_continuous; last exact: cst_continuous.
  by move=> x; exact: cvg_id.
move=> x; exact (@continuous_comp X (X * Y)%type line
  (fun t => (t,y)) f x (cv x) (cf (x,y))).
Qed.

(** Source for [aer_contact_tolerance]: blueprint ct:new-weak-uniform.
    Choice of a uniform tolerance in the integrand. *)
Lemma aer_contact_tolerance (e : R) :
    0 < e -> exists q, 0 < q /\ b * q < e.
Proof.
move=> ep; have bp := aer_contact_action_norm act.
have b1 : 0 < b+1 by lra.
exists (e/(b+1)); split; first by rewrite divr_gt0.
by rewrite mulrA ltr_pdivrMr // mulrDr mulr1 [b*e]mulrC; lra.
Qed.

(** Source for [aer_contact_action_continuous]: blueprint ct:new-weak-uniform.
    Integrating the first variable over a compact set leaves
    a continuous function of the second variable. *)
Theorem aer_contact_action_continuous (f : X * Y -> line) :
    compact K -> continuous f ->
    continuous (fun y => (A (fun x => f (x,y)) : line)).
Proof.
move=> ck cf y U /nbhs_ballP[e ep ball].
have [q [qp small]] := aer_contact_tolerance ep.
have [V [op [vy close]]] := @compact_sections_locally_uniform R X Y f
  K y q cf ck qp.
have nv : nbhs y V := open_nbhs_nbhs (conj op vy).
apply: filterS nv=> z vz.
apply: ball.
change (is_true (`|A (fun x => f (x,y)) - A (fun x => f (x,z))| < e)).
rewrite distrC; apply: le_lt_trans _ small.
apply: (@aer_contact_action_diff_bound _ _ q
  (@aer_contact_fibre f z cf) (@aer_contact_fibre f y cf) (ltW qp)).
by move=> x hx; exact: ltW (close z x vz hx).
Qed.
End Action.
