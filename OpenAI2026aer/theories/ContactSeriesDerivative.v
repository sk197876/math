(** OpenAI (2026), Lemma 4.1. Continuity and differentiation
    of locally uniformly converging series. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve FlatChainsModNuRealLimits
  ArchimedeanReciprocal.
From OpenAI2026aer Require Import InwardCalculus ContactSeries ContactDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Series.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation limr := (@aer_contact_limit R).

(** Source for [aer_contact_uniform_continuous]: blueprint ct:new-periodised.
    The limit of continuous functions converging uniformly
    in a neighbourhood of each point is continuous. *)
Lemma aer_contact_uniform_continuous (X : topologicalType)
    (u : nat -> X -> line) (f : X -> line) :
    (forall n, continuous (u n)) ->
    (forall x : X, exists V : set X, nbhs x V /\ aer_contact_uniform u V f) ->
    continuous f.
Proof.
move=> cu loc x W /nbhs_ballP[e ep ballW].
have [V [vx uniform]] := loc x.
have third : 0 < e / 3 by rewrite divr_gt0.
have [n err] := uniform _ third.
have bn : nbhs (u n x) (ball (u n x) (e/3)).
  by apply/nbhs_ballP; exists (e/3).
have nx : nbhs x [set y | `|u n x - u n y| < e/3] := cu n x _ bn.
apply: filterS (filterI vx nx)=> y [vy near].
apply: ballW; change (is_true (`|f x - f y| < e)).
have h1 := err n (leqnn n) x (nbhs_singleton vx).
have h2 := err n (leqnn n) y vy.
have h3 : `|u n x - u n y| < e/3 := near.
rewrite ltr_norml in h1; rewrite ltr_norml in h2.
rewrite ltr_norml in h3; rewrite ltr_norml.
have [l1 u1] := andP h1; have [l2 u2] := andP h2; have [l3 u3] := andP h3.
by apply/andP; split; lra.
Qed.

(** Source for [aer_contact_limit_quotient]: blueprint ct:new-periodised.
    At a fixed increment the difference quotients converge. *)
Lemma aer_contact_limit_quotient (u : nat -> R -> R) (f : R -> R) (x h : R) :
    (forall t, limr (fun n => u n t) (f t)) ->
    limr (fun n => (u n (x+h) - u n x) / h) ((f (x+h) - f x) / h).
Proof.
move=> cv.
have l := @nu_eps_affine R _ _ _ _ 1 (cv (x+h)) (cv x).
have d : limr (fun n => u n (x+h) - u n x) (f (x+h) - f x).
  move=> e ep; have [N cn] := l e ep.
  exists N=> n hn; by have h' := cn n hn; rewrite !mul1r in h'.
have m := @nu_eps_scale R _ _ h^-1 d.
move=> e ep; have [N cn] := m e ep.
exists N=> n hn; by rewrite [(u _ _ - _) * _]mulrC [(f _ - _) * _]mulrC; exact: cn.
Qed.

(** Source for [aer_contact_limit_derivative]: blueprint ct:new-periodised.
    The uniform bound for the derivatives on a neighbourhood
    controls all sufficiently late secants there. *)
Theorem aer_contact_limit_derivative (u v : nat -> R -> R)
    (f g : line -> line) (x r : R) :
    0 < r -> continuous g ->
    (forall t, limr (fun n => u n t) (f t)) ->
    (forall n t, `|t-x| < r -> D (u n) t (v n t)) ->
    aer_contact_uniform v [set t | `|t-x| < r] g -> D f x (g x).
Proof.
move=> rp cg cv der uniform e ep.
have qp : 0 < e / 4 by rewrite divr_gt0.
have [N err] := uniform _ qp.
have bn : nbhs (g x) (ball (g x) (e/4)) by apply/nbhs_ballP; exists (e/4).
have /nbhs_ballP[d dp close] := cg x _ bn.
exists (Num.min r d); split; first by rewrite lt_min rp dp.
move=> h /andP[hp]; rewrite lt_min=> /andP[hr hd].
have ne : h != 0 by rewrite -normr_gt0.
have bound n : (N <= n)%N ->
    g x-e/2 <= (u n (x+h)-u n x)/h <= g x+e/2.
  move=> hn.
  apply: (@aer_contact_secant R (u n) x h _ _ ne)=> t ht.
  have tr := le_lt_trans ht hr.
  exists (v n t); split; first exact: der n t tr.
  have xt : `|x-t| < d by rewrite distrC; exact: le_lt_trans ht hd.
  have h1 : `|g x - g t| < e/4 := close _ xt.
  have h2 := err n hn t tr.
  rewrite ltr_norml in h1; rewrite ltr_norml in h2.
  have [l1 u1] := andP h1; have [l2 u2] := andP h2.
  by apply/andP; split; lra.
have step := @aer_contact_limit_bound R _ _ _ _
  (@aer_contact_limit_quotient u f x h cv) (ex_intro _ N bound).
have [lo hi] := andP step.
rewrite ltr_norml; by apply/andP; split; lra.
Qed.
End Series.
