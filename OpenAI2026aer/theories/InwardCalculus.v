(** OpenAI (2026), Proposition 8.3, blueprint in:bootstrap.
    Comparison of differentiable functions of the inward parameter.
    We use the two-sided derivative of Federer (1969), 2.9.19, p. 163.
    The weights in eq:in:variables have exponent at least four. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCalculus.
Variable R : realType.
Local Notation D := (@has_real_curve_derivative R).

(** Source for [aer_last_contact]: blueprint in:bootstrap.
    Before a value strictly above the level, take the last point at or
    below the level. The conclusion includes the endpoint a. *)
Lemma aer_last_contact (f : R -> R) (a b c : R) :
  a <= b -> f a <= c -> c < f b ->
  (forall x, a <= x <= b -> exists d, D f x d) ->
  exists t, a <= t < b /\ f t = c /\ forall x, t < x <= b -> c < f x.
Proof.
move=> ab low high diff.
pose S := [set x | a <= x <= b /\ f x <= c].
have start : S a by split=> //; rewrite lexx ab.
have has : S !=set0 by exists a.
have upper : ubound S b by move=> x [/andP[_ hx] _].
have bounded : has_ubound S by exists b.
pose t := sup S.
have at_ : a <= t := ub_le_sup bounded start.
have tb : t <= b := ge_sup has upper.
have [v deriv] := diff t (andb_true_intro (conj at_ tb)).
have cont (e : R) : 0 < e -> exists d : R, 0 < d /\
    forall x, `|t-x| < d -> `|f t-f x| < e.
  move=> e0; have cv := real_derivative_continuous_at deriv.
  have near : nbhs (f t : real_line_metric R) (ball (f t : real_line_metric R) e).
    by apply/nbhs_ballP; exists e.
  have /nbhs_ballP[d d0 sub] := cv _ near.
  by exists d; split=> // x hx; exact: (sub x hx).
have ft : f t <= c.
  rewrite leNgt; apply/negP=> above.
  have [d [d0 close]] := cont _ (ltac:(by rewrite subr_gt0; exact: above) : 0 < f t-c).
  have [x [range small] near] := sup_adherent d0 (conj has bounded).
  have xt : x <= t := ub_le_sup bounded (conj range small).
  have nx : `|t-x| < d by rewrite ger0_norm ?subr_ge0 // ltrBlDr addrC -ltrBlDr.
  have := le_lt_trans (ler_norm _) (close x nx); lra.
have tb' : t < b.
  case: (eqVneq t b)=> [same|ne]; first by rewrite same in ft; move: high; rewrite ltNge ft.
  by rewrite lt_neqAle ne tb.
have higher x : t < x <= b -> c < f x.
  move=> /andP[tx xb]; rewrite ltNge; apply/negP=> small.
  have sx : S x by split=> //; rewrite xb (le_trans at_ (ltW tx)).
  by have := ub_le_sup bounded sx; rewrite leNgt tx.
exists t; split; first by rewrite at_ tb'.
split=> //; apply/eqP; rewrite eq_le ft /= leNgt; apply/negP=> below.
have [d [d0 close]] := cont _ (ltac:(by rewrite subr_gt0; exact: below) : 0 < c-f t).
pose x := t + Num.min (b-t) d / 2.
have db : 0 < Num.min (b-t) d by rewrite lt_min subr_gt0 tb' d0.
have db1 : Num.min (b-t) d <= b-t by rewrite ge_min lexx.
have db2 : Num.min (b-t) d <= d by rewrite ge_min lexx orbT.
have tx : t < x <= b by apply/andP; split; rewrite /x; lra.
have nx : `|t-x| < d by rewrite distrC ger0_norm /x; lra.
have strict := higher x tx.
have opp := close x nx; rewrite distrC in opp.
have := le_lt_trans (ler_norm _) opp; lra.
Qed.

(** Source for [aer_no_upward_crossing]: blueprint in:bootstrap.
    An upper barrier needs a strict derivative inequality only at
    points of contact. *)
Lemma aer_no_upward_crossing (f : R -> R) (a b c : R) :
  a <= b -> f a <= c ->
  (forall x, a <= x <= b -> exists d, D f x d /\ (f x = c -> d < 0)) ->
  f b <= c.
Proof.
move=> ab low diff; rewrite leNgt; apply/negP=> high.
have all x : a <= x <= b -> exists d, D f x d.
  by move=> hx; have [d [deriv _]] := diff x hx; exists d.
have [t [/andP[at_ tb] [level higher]]] := aer_last_contact ab low high all.
have [v [deriv sign]] := diff t (andb_true_intro (conj at_ (ltW tb))).
have v0 := sign level.
have [d [d0 close]] := deriv (-v) (ltac:(by rewrite oppr_gt0)).
pose h := Num.min (b-t) d / 2.
have db : 0 < Num.min (b-t) d by rewrite lt_min subr_gt0 tb d0.
have db1 : Num.min (b-t) d <= b-t by rewrite ge_min lexx.
have db2 : Num.min (b-t) d <= d by rewrite ge_min lexx orbT.
have h0 : 0 < h by rewrite /h; lra.
have near : 0 < `|h| < d by rewrite (gtr0_norm h0) h0 /h; lra.
have step : t < t+h <= b by apply/andP; split; rewrite /h; lra.
have pos : 0 < (f (t+h) - f t)/h by rewrite divr_gt0 // level subr_gt0; exact: higher.
have := le_lt_trans (ler_norm _) (close h near); lra.
Qed.

(** Source for [aer_upper_slope]: blueprint in:bootstrap, integration
    of a uniform upper bound for the derivative on a logarithmic interval. *)
Lemma aer_upper_slope (f : R -> R) (a b C : R) :
  a <= b -> (forall x, a <= x <= b -> exists d, D f x d /\ d <= C) ->
  f b - f a <= C * (b-a).
Proof.
move=> ab diff.
case: (eqVneq a b)=> [->|ne]; first by rewrite !subrr mulr0.
have gap : 0 < b-a by rewrite subr_gt0 lt_neqAle ne ab.
rewrite leNgt; apply/negP=> strict.
have slope : C < (f b - f a)/(b-a) by rewrite ltr_pdivlMr.
pose m := (C + (f b-f a)/(b-a))/2.
have [Cm msmall] := midf_lt slope.
have limit : f b - m*b <= f a - m*a.
  apply: (@aer_no_upward_crossing (fun x => f x-m*x) a b _ ab (lexx _)).
  move=> x hx; have [d [deriv bound]] := diff x hx.
  exists (d-m); split.
  - exact: has_real_curve_derivative_subtract deriv (scalar_slope_actual_derivative m x).
  by move=> _; rewrite subr_lt0; exact: le_lt_trans bound Cm.
have high : m*(b-a) < f b-f a by rewrite -ltr_pdivlMr.
rewrite mulrBr in high; lra.
Qed.

(** Source for [aer_lower_slope]: blueprint in:bootstrap.
    Apply the upper estimate to the negative function. *)
Lemma aer_lower_slope (f : R -> R) (a b C : R) :
  a <= b -> (forall x, a <= x <= b -> exists d, D f x d /\ C <= d) ->
  C * (b-a) <= f b - f a.
Proof.
move=> ab diff.
have upper : (-1)*f b - (-1)*f a <= -C*(b-a).
  apply: (@aer_upper_slope (fun x => (-1)*f x) a b (-C) ab).
  move=> x hx; have [d [deriv bound]] := diff x hx.
  exists (-1*d); split; first exact: real_curve_derivative_scale (-1) deriv.
  by rewrite mulN1r lerN2.
rewrite !mulN1r mulNr in upper; lra.
Qed.

(** Source for [aer_no_riccati_growth]: blueprint in:bootstrap.
    The reciprocal would become nonpositive in finite inward time. *)
Theorem aer_no_riccati_growth (f : R -> R) (a c : R) :
  0 < c -> (forall x, a <= x -> 0 < f x) ->
  (forall x, a <= x -> exists d, D f x d /\ c * (f x)^+2 <= d) -> False.
Proof.
move=> c0 positive diff.
pose b := a + (f a)^-1 / c.
have fa := positive a (lexx _).
have ab : a <= b by rewrite /b lerDl divr_ge0 ?invr_ge0 ?ltW.
have upper : (f b)^-1 - (f a)^-1 <= -c*(b-a).
  apply: (@aer_upper_slope (fun x => (f x)^-1) a b (-c) ab).
  move=> x /andP[ax _]; have [d [deriv bound]] := diff x ax.
  have fx := positive x ax.
  have inverse := real_curve_reciprocal_actual_derivative (lt0r_neq0 fx).
  exists (d * -((f x)^-1 ^+ 2)); split.
  - exact: (real_curve_derivative_compose deriv inverse).
  by rewrite mulrN lerN2 exprVn ler_pdivlMr ?exprn_gt0.
have endpoint : -c*(b-a) = -(f a)^-1.
  by rewrite /b addrAC subrr add0r mulNr mulrC divfK ?gt_eqF.
have pos : 0 < (f b)^-1 by rewrite invr_gt0; exact: positive.
rewrite endpoint in upper; lra.
Qed.
End InwardCalculus.
