(** OpenAI (2026), Section 2, Lemma 2.10. Differentiation
    when both the measure and the multiplier vary with the radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  CompactSectionUniform RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import InwardCalculus.
From OpenAI2026aer Require Import ContactAction ContactDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.


Section MovingAction.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

(** Source for [aer_moving_increment]: blueprint eq:lt:height-gaussian.
    The integral of a fixed test varies continuously with the scale. *)
Lemma aer_moving_increment (f : R -> R) (t a e : R) :
  D f t a -> 0 < e -> exists d : R, 0 < d /\
  forall h, `|h| < d -> `|f (t+h) - f t| < e.
Proof.
move=> diff ep.
have near : nbhs (f t : line) (ball (f t : line) e).
  by apply/nbhs_ballP; exists e.
have cv := real_derivative_continuous_at diff.
have /nbhs_ballP[d dp sub] := cv _ near.
exists d; split=> // h small.
rewrite distrC; apply: (sub (t+h)).
change (is_true (`|t-(t+h)| < d)).
by rewrite opprD addrA subrr add0r normrN.
Qed.

Variable X : topologicalType.
Variable K : set X.
Variable t : R.
Variables (f g : X * line -> line).
Hypotheses (ck : compact K) (cf : continuous f) (cg : continuous g).
Local Notation F u := (fun x : X => f (x,u)).
Local Notation G := (fun x : X => g (x,t)).
Local Notation Q h := (fun x : X => h^-1 * (f (x,t+h)-f (x,t))).
Variables (r : R) (rp : 0 < r).
Hypothesis df : forall x u, K x -> `|u-t| < r ->
  D (fun v => f (x,v)) u (g (x,u)).

(** Source for [aer_moving_secants]: blueprint eq:lt:height-gaussian.
    Compactness gives a single neighbourhood on which the secants
    approximate the derivative at every point of the carrier. *)
Lemma aer_moving_secants (q : R) : 0 < q ->
  exists d : R, 0 < d /\ forall h : R, 0 < `|h| < d ->
  continuous (Q h : X -> line) /\ forall x, K x -> `|Q h x - G x| <= q.
Proof.
move=> qp.
have [V [op [vt close]]] := @compact_sections_locally_uniform R X line g
  K t q cg ck qp.
have nv : nbhs (t : line) V := open_nbhs_nbhs (conj op vt).
have /nbhs_ballP[d dp nearV] := nv.
exists (Num.min r d); split; first by rewrite lt_min rp dp.
move=> h /andP[hp]; rewrite lt_min=> /andP[hr hd].
have ne : h != 0 by rewrite -normr_gt0.
have cF u : continuous (F u) := @aer_contact_fibre R X line f u cf.
split.
- move=> x; apply: (@continuousM R X (fun _ => h^-1) _ x); first exact: cvg_cst.
  exact (@continuousB R R^o X _ _ x (cF (t+h) x) (cF t x)).
move=> x hx.
have local u : `|u-t| <= `|h| ->
    exists v, D (fun w => f (x,w)) u v /\ G x - q <= v <= G x + q.
  move=> le; exists (g (x,u)); split; first exact (@df x u hx (le_lt_trans le hr)).
  have vu : V u.
    apply: nearV; change (is_true (`|t-u| < d)).
    by rewrite distrC; exact (le_lt_trans le hd).
  have h' := close u x vu hx; rewrite ltr_norml in h'.
  have [lo hi] := andP h'; by apply/andP; split; lra.
have /andP[lo hi] := @aer_contact_secant R (fun w => f (x,w)) t h _ _ ne local.
rewrite [h^-1 * _]mulrC ler_norml.
by apply/andP; split; lra.
Qed.

Variables A B : R -> (X -> R) -> R.
Local Notation one := (fun _ : X => (1 : R)).
Hypotheses (tp : 0 < t)
  (act : forall u, 0 < u -> @aer_contact_action R X K (A u) (A u one))
  (diff : forall v : X -> line, continuous v -> D (fun u => A u v) t (B t v)).

(** Source for [aer_moving_action]: blueprint eq:lt:height-gaussian,
    sentence about a differentiable family of multipliers. Split
    the secant into the variation of the measure on the fixed test
    and the new measure applied to the secant of the test. *)
Theorem aer_moving_action :
  D (fun u => A u (F u)) t (B t (F t) + A t G).
Proof.
have cF u : continuous (F u) := @aer_contact_fibre R X line f u cf.
have cG : continuous G := @aer_contact_fibre R X line g t cg.
have c1 : continuous (one : X -> line) := @cst_continuous X line 1.
move=> e ep.
have e3 : 0 < e/3 by rewrite divr_gt0 // ltr0n.
have [d1 [p1 mass]] := aer_moving_increment (@diff one c1) (ltr01 : (0:R)<1).
have [d2 [p2 fixed]] := @diff (F t) (cF t) _ e3.
have [d3 [p3 next]] := aer_moving_increment (@diff G cG) e3.
pose b := A t one + 1.
have bp : 0 < b by rewrite /b; have := aer_contact_action_norm (@act _ tp); lra.
pose q := e/3/b.
have qp : 0 < q by rewrite /q divr_gt0.
have [d4 [p4 error]] := aer_moving_secants qp.
exists (Num.min t (Num.min d1 (Num.min d2 (Num.min d3 d4)))).
split; first by rewrite !lt_min tp p1 p2 p3 p4.
move=> h /andP[hp]; rewrite !lt_min=> /andP[ht /andP[h1 /andP[h2 /andP[h3 h4]]]].
have pos : 0 < t+h by move: ht; rewrite ltr_norml=> /andP[lo _]; lra.
have a := @act _ pos.
have [cq eqn] := error h (ltac:(by rewrite hp h4)).
have approx := @aer_contact_action_diff_bound R X K (A (t+h)) _ a (Q h) G q
  cq cG (ltW qp) eqn.
have bound : A (t+h) one <= b.
  have := mass h h1; rewrite ltr_norml /b=> /andP[_ high]; lra.
have small : `|A (t+h) (Q h) - A (t+h) G| <= e/3.
  apply: (le_trans approx); apply: (le_trans (ler_wpM2r (ltW qp) bound)).
  by rewrite /q [leLHS]mulrC divfK // (gt_eqF bp).
have cb : continuous (fun x => (f (x,t+h)-f (x,t) : line)).
  move=> x; exact (@continuousB R R^o X _ _ x (cF (t+h) x) (cF t x)).
have sep : A (t+h) (Q h) = (A (t+h) (F (t+h)) - A (t+h) (F t))/h.
  rewrite (@aer_contact_action_scale R X K _ _ a _ _ cb)
    (@aer_contact_action_sub R X K _ _ a _ _ (cF _) (cF _)).
  exact: mulrC.
have first : `|(A (t+h) (F t) - A t (F t))/h - B t (F t)| < e/3.
  exact (fixed h (ltac:(by rewrite hp h2))).
have last := next h h3.
rewrite sep in small.
change (is_true (`|(A (t+h) (F (t+h)) - A t (F t))/h - (B t (F t) + A t G)| < e)).
rewrite ler_norml mulrBl in small; rewrite ltr_norml mulrBl in first.
rewrite ltr_norml in last.
rewrite ltr_norml mulrBl.
move: small first last=> /andP[a1 a2] /andP[b1 b2] /andP[cx cy].
by apply/andP; split; lra.
Qed.
End MovingAction.
