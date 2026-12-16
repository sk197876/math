(** OpenAI (2026), Lemma 4.1. Differentiate the sums of
    translates along the spatial and vertical lines. *)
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
  ContactAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Derivative.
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

(** Source for [aer_contact_derivative_add]: blueprint ct:new-periodised.
    The two terms added at each step may be differentiated
    separately. *)
Lemma aer_contact_derivative_add (f g : R -> R) (x u v : R) :
    D f x u -> D g x v -> D (fun t => f t + g t) x (u+v).
Proof.
move=> df dg.
have d := has_real_curve_derivative_subtract df
  (real_curve_derivative_scale (-1) dg).
have eq : (fun t => f t - (-1)*g t) = (fun t => f t + g t).
  by apply: funext=> t; rewrite mulN1r opprK.
by rewrite eq mulN1r opprK in d.
Qed.

(** Source for [aer_contact_partial_derivative]: blueprint ct:new-periodised.
    The common factor d is one for space and the current
    scale for time. *)
Lemma aer_contact_partial_derivative (k p : R -> R -> R) (x s : R -> R)
    (t d : R) :
    (forall c, D (fun u => k (x u+c) (floor (s u))) t
      (d * p (x t+c) (floor (s t)))) ->
    forall n, D (fun u => part k n (x u,s u)) t (d * part p n (x t,s t)).
Proof.
move=> diff.
have step h n u :
    part h n.+1 (x u,s u) = part h n (x u,s u) +
    (h (x u+n.+1%:R * l) (floor (s u)) + h (x u-n.+1%:R * l) (floor (s u))).
  by rewrite -(@aer_contact_partial_step R a l h n (x u,s u)) addrC subrK.
elim=> [|n ih].
- have eq h u : part h 0 (x u,s u) = h (x u+0) (floor (s u)).
    by rewrite /part /= big_ord0 !addr0.
  have e : (fun u => part k 0 (x u,s u)) =
      (fun u => k (x u+0) (floor (s u))) by apply: funext=> u; exact: eq.
  by rewrite e eq; exact: diff.
- have e : (fun u => part k n.+1 (x u,s u)) =
      (fun u => part k n (x u,s u) +
        (k (x u+n.+1%:R * l) (floor (s u)) + k (x u-n.+1%:R * l) (floor (s u)))).
    by apply: funext=> u; exact: step.
  have expand (u v w : R) : d*(u+(v+w)) = d*u+(d*v+d*w) by ring.
  rewrite e step expand.
  exact (aer_contact_derivative_add ih (aer_contact_derivative_add
    (diff (n.+1%:R * l)) (diff (-(n.+1%:R * l))))).
Qed.

(** Source for [aer_contact_shift_derivative]: blueprint ct:new-periodised.
    Constant translations do not change the increment. *)
Lemma aer_contact_shift_derivative (f : R -> R) (c x u : R) :
    D f (x+c) u -> D (fun t => f (t+c)) x u.
Proof.
move=> df e ep; have [r [rp close]] := df e ep.
exists r; split; first exact rp.
by move=> h hh; rewrite addrAC; exact (close h hh).
Qed.

(** Source for [aer_contact_floor_derivative]: blueprint ct:new-periodised.
    The positive extension has no effect locally above a/2. *)
Lemma aer_contact_floor_derivative (f : R -> R) (s u : R) :
    a/2 < s -> D f s u -> D (fun t => f (floor t)) s u.
Proof.
move=> gt df e ep; have [r [rp close]] := df e ep.
exists (Num.min r (s-a/2)); split; first by rewrite lt_min rp subr_gt0.
move=> h /andP[hp]; rewrite lt_min=> /andP[hr hs].
have ph : a/2 <= s+h by rewrite ltr_norml in hs; have := (andP hs).1; lra.
rewrite /floor (max_r ph) (max_r (ltW gt)).
apply: close; by rewrite hp hr.
Qed.

Hypothesis ap : 0 < a.
Variables k p : R -> R -> R.
Variables f g : line * line -> line.
Hypothesis uk : per k f.
Hypothesis up : per p g.
Hypothesis cg : continuous g.

(** Source for [aer_contact_periodisation_dx]: blueprint ct:new-periodised.
    On a fixed spatial line the derivative is the limit of
    the sums of the translated derivatives. *)
Theorem aer_contact_periodisation_dx :
    (forall x s, D (fun t => k t s) x (p x s)) ->
    forall x s, D (fun t => f (t,s)) x (g (x,s)).
Proof.
move=> diff x s.
have [L [al interior]] := @aer_contact_rectangle R a x s ap.
apply: (@aer_contact_limit_derivative R
  (fun n t => part k n (t,s)) (fun n t => part p n (t,s))
  (fun t => f (t,s)) (fun t => g (t,s)) x 1 ltr01
  (@aer_contact_fibre R line line g s cg)).
- move=> t; exact (@aer_contact_periodisation_point R a l ap k f uk t s).
- move=> n t _.
  have h := @aer_contact_partial_derivative k p id (fun _ => s) t 1
    (ltac:(move=> c; rewrite mul1r;
      exact (@aer_contact_shift_derivative (fun y => k y (floor s)) c t _
        (diff (t+c) (floor s))))) n.
  by rewrite mul1r in h.
- move=> e ep; have [N bound] := @up L al e ep.
  exists N=> n hn t ht; apply: (bound n hn (t,s)).
  by apply: interior; [rewrite distrC | rewrite subrr normr0].
Qed.

(** Source for [aer_contact_periodisation_dt]: blueprint ct:new-periodised.
    In a neighbourhood of a scale at least a the time
    derivatives converge uniformly with the scale factor. *)
Theorem aer_contact_periodisation_dt :
    (forall x s, 0 < s -> D (k x) s (s * p x s)) ->
    forall x s, a <= s -> D (fun t => f (x,t)) s (s * g (x,s)).
Proof.
move=> diff x s as'.
have [L [al interior]] := @aer_contact_rectangle R a x s ap.
have lp := lt_le_trans ap al.
have r0 : 0 < Num.min 1 (a/2) by rewrite lt_min ltr01 divr_gt0.
have cs : continuous (fun t : line => (x,t)).
  apply: topological_pair_continuous; first exact: cst_continuous.
  by move=> t; exact: cvg_id.
have ch : continuous (fun t : line => (t * g (x,t) : line)).
  move=> t; apply: (@continuousM R line id (fun t => g (x,t)) t).
  - exact: cvg_id.
  - exact (@continuous_comp line (line * line)%type line (fun t => (x,t)) g
      t (cs t) (@cg (x,t))).
apply: (@aer_contact_limit_derivative R
  (fun n t => part k n (x,t)) (fun n t => t * part p n (x,t))
  (fun t => f (x,t)) (fun t => t * g (x,t)) s _ r0 ch).
- move=> t; exact (@aer_contact_periodisation_point R a l ap k f uk x t).
- move=> n t; rewrite lt_min=> /andP[_ ht].
  have at' : a/2 < t by rewrite ltr_norml in ht; have := (andP ht).1; lra.
  apply: (@aer_contact_partial_derivative k p (fun _ => x) id t t _ n).
  move=> c; rewrite /id.
  apply: (@aer_contact_floor_derivative (k (x+c)) t _ at').
  rewrite /floor (max_r (ltW at')); apply: diff.
  exact (lt_trans (divr_gt0 ap (ltr0n R 2)) at').
- move=> e ep; have [N bound] := @up L al _ (divr_gt0 ep lp).
  exists N=> n hn t ht.
  have near : box L (x,t).
    apply: interior; first by rewrite subrr normr0.
    by rewrite distrC; move: ht; rewrite /= lt_min=> /andP[].
  have err := bound n hn _ near.
  rewrite -mulrBr normrM.
  apply: le_lt_trans (ler_wpM2r (normr_ge0 _) (proj2 near)) _.
  by rewrite mulrC -ltr_pdivlMr.
Qed.
End Derivative.
