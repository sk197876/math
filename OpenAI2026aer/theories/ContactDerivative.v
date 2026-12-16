(** OpenAI (2026), Lemma 4.1. Differentiation of
    parameter-dependent integrals over compact sets. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  CompactSectionUniform RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import InwardCalculus.
From OpenAI2026aer Require Import ContactAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section ContactCurves.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

(** Source for [aer_contact_secant]: blueprint ct:new-weak-uniform.
    A two-sided derivative bound on the segment from x to x+h
    yields the same bound on the difference quotient. *)
Lemma aer_contact_secant (f : R -> R) (x h l u : R) :
    h != 0 -> (forall t, `|t-x| <= `|h| ->
      exists d, D f t d /\ l <= d <= u) ->
    l <= (f (x+h) - f x) / h <= u.
Proof.
move=> ne diff.
have seg a b : a <= b -> (forall t, a <= t <= b -> `|t-x| <= `|h|) ->
    l * (b-a) <= f b - f a <= u * (b-a).
  move=> ab sub; apply/andP; split.
  - apply: (@aer_lower_slope R f a b l ab)=> t ht.
    by have [d [df /andP[lo _]]] := diff t (sub _ ht); exists d.
  - apply: (@aer_upper_slope R f a b u ab)=> t ht.
    by have [d [df /andP[_ hi]]] := diff t (sub _ ht); exists d.
case: (ltP 0 h)=> hp.
- have /andP[lo hi] := seg x (x+h) (ltac:(by lra))
    (ltac:(move=> t /andP[xt th]; rewrite ler_norml (gtr0_norm hp);
      by apply/andP; split; lra)).
  have eq : x+h-x = h by rewrite addrAC subrr add0r.
  rewrite eq in lo hi.
  by rewrite ler_pdivlMr // ler_pdivrMr // lo hi.
- have hn : 0 < -h by rewrite oppr_gt0 lt_neqAle ne hp.
  have /andP[lo hi] := seg (x+h) x (ltac:(by lra))
    (ltac:(move=> t /andP[ht tx]; rewrite ler_norml (ler0_norm hp);
      by apply/andP; split; lra)).
  have eq : x - (x+h) = -h by ring.
  have sym : (f (x+h)-f x)/h = (f x-f (x+h)) / -h.
    by rewrite invrN -[f x-f (x+h)]opprB mulrNN.
  rewrite eq in lo hi.
  by rewrite sym ler_pdivlMr // ler_pdivrMr // lo hi.
Qed.

Variable X : topologicalType.
Variable K : set X.
Variable A : (X -> R) -> R.
Variable b : R.
Hypothesis act : @aer_contact_action R X K A b.

(** Source for [aer_contact_action_derivative]: blueprint ct:new-weak-uniform.
    Continuity of the derivative gives a common error bound
    for the secants at every point of the compact carrier. *)
Theorem aer_contact_action_derivative (f g : X * line -> line) (t r : R) :
    compact K -> continuous f -> continuous g -> 0 < r ->
    (forall x u, K x -> `|u-t| < r ->
      D (fun v => f (x,v)) u (g (x,u))) ->
    D (fun v => A (fun x => f (x,v))) t (A (fun x => g (x,t))).
Proof.
move=> ck cf cg rp df e ep.
have [q [qp small]] := @aer_contact_tolerance R X K A b act e ep.
have [V [op [vt close]]] := @compact_sections_locally_uniform R X line g
  K t q cg ck qp.
have nv : nbhs (t : line) V := open_nbhs_nbhs (conj op vt).
have /nbhs_ballP[d dp nearV] := nv.
exists (Num.min r d); split; first by rewrite lt_min rp dp.
move=> h /andP[hp]; rewrite lt_min=> /andP[hr hd].
have ne : h != 0 by rewrite -normr_gt0.
pose F u x := f (x,u).
pose G x := g (x,t).
pose Q x := h^-1 * (F (t+h) x - F t x).
have cF u : continuous (F u) := @aer_contact_fibre R X line f u cf.
have cG : continuous G := @aer_contact_fibre R X line g t cg.
have cB : continuous (fun x => (F (t+h) x - F t x : line)).
  move=> x; exact (@continuousB R R^o X _ _ x (cF (t+h) x) (cF t x)).
have cQ : continuous (Q : X -> line).
  move=> x; apply: (@continuousM R X (fun _ => h^-1) _ x); last exact: cB.
  exact: cvg_cst.
have eq : (A (F (t+h))-A (F t)) / h = A Q.
  rewrite /Q (@aer_contact_action_scale R X K A b act _ _ cB)
    (@aer_contact_action_sub R X K A b act _ _ (cF _) (cF _)).
  exact: mulrC.
change (is_true (`|(A (F (t+h))-A (F t)) / h - A G| < e)).
rewrite eq; apply: le_lt_trans _ small.
apply: (@aer_contact_action_diff_bound R X K A b act Q G q cQ cG (ltW qp)).
move=> x hx.
have local u : `|u-t| <= `|h| ->
    exists v, D (fun w => f (x,w)) u v /\ G x - q <= v <= G x + q.
  move=> le; exists (g (x,u)); split; first exact: df x u hx (le_lt_trans le hr).
  have vu : V u.
    apply: nearV; change (is_true (`|t-u| < d)).
    by rewrite distrC; exact: le_lt_trans le hd.
  have h' := close u x vu hx; rewrite ltr_norml in h'.
  have [lo hi] := andP h'; rewrite /G; by apply/andP; split; lra.
have /andP[lo hi] := @aer_contact_secant (fun w => f (x,w)) t h _ _ ne local.
rewrite /Q /F [h^-1 * _]mulrC ler_norml.
by apply/andP; split; lra.
Qed.
End ContactCurves.
