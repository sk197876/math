(** OpenAI (2026), Lemma 4.1. A small linear penalty gives
    a strict heat inequality on any bounded strip. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground CompactMetricSubset TopologicalProductMaps
  CompactMaximum InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateMetric FiniteCoordinates RealCurveDerivativeUP
  EuclideanCoordinateLineTopology InnerNormedTopology
  RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import ContactAction ContactActionAlgebra
  ContactInterval ContactPrimitive ContactDerivative ContactPotential
  ContactHeat ContactConvolution ContactMaximum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Penalty.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (metric_product [the metricType R of X]
  [the metricType R of line]).
Local Notation e := (@coordinate_basis R n).
Local Notation der := (@has_real_curve_derivative R).
Local Notation P := (@aer_contact_potential R X).
Variable Z : topologicalType.
Variable j : Z -> X.
Local Notation H := (@aer_contact_convolution R n Z j).
Local Notation act := (@aer_contact_action R Z setT).

(** Source for [aer_contact_oscillation]: blueprint ct:new-periodised.
    Only the oscillation at arbitrarily large scales is needed
    to integrate a kernel against a measure with zero mass. *)
Definition aer_contact_oscillation (k : X * line -> line) :=
  forall L d : R, 0 < d -> exists T : R, L <= T /\
    forall x, `|k (x,T) - k (0,T)| < d.

(** Source for [aer_contact_scale]: blueprint ct:contact.
    Choose a positive tolerance after fixing a uniform bound. *)
Lemma aer_contact_scale (M e : R) :
    0 <= M -> 0 < e -> exists d, 0 < d /\ M * d < e.
Proof.
move=> mp ep.
have p : 0 < M+1 by lra.
exists (e/(M+1)); split; first by rewrite divr_gt0.
by rewrite mulrA ltr_pdivrMr // mulrDr mulr1 [M*e]mulrC; lra.
Qed.

Hypothesis cj : continuous j.

(** Source for [aer_contact_small_end]: blueprint ct:new-periodised.
    The upper endpoint can be fixed before the choice of a
    probability measure on the entrance boundary. *)
Theorem aer_contact_small_end (k : X * line -> line) (S b d : R) :
    continuous k -> aer_contact_oscillation k ->
    0 <= S -> 0 <= b -> 0 < d ->
    exists T, S <= T /\ forall A, act A b -> A (fun _ => 1) = 0 ->
      forall x (s : R), 0 < s -> s <= S -> `|s * H A k (x,T)| < d.
Proof.
move=> ck flat sp bp dp.
have [e [ep small]] := aer_contact_scale sp dp.
have [q [qp small']] := aer_contact_scale bp ep.
have [T [st close]] := flat S q qp.
exists T; split=> // A ha zero x s pos bound.
have cf := @aer_contact_translate R n Z j cj k x T ck.
have c : continuous (fun _ : Z => k (0,T)) := @cst_continuous Z line (k (0,T)).
have eq : H A k (x,T) = A (fun z => k (x-j z,T) - k (0,T)).
  rewrite (@aer_contact_action_sub R Z _ _ _ ha _ _ cf c)
    (@aer_contact_action_constant R Z _ _ _ ha (k (0,T))) zero mulr0 subr0.
  by [].
rewrite eq normrM (gtr0_norm pos).
have cg : continuous (fun z => (k (x-j z,T) - k (0,T) : line)).
  by move=> z; exact (@continuousB R R^o Z _ _ z (cf z) (c z)).
have le := @aer_contact_action_bound R Z _ _ _ ha _ q cg (ltW qp)
  (fun z _ => ltW (close (x-j z))).
apply: le_lt_trans _ small.
exact: ler_pM (ltW pos) (normr_ge0 _) bound (le_trans le (ltW small')).
Qed.

Variable A : (Z -> R) -> R.
Variable k : X * line -> line.
Variables T d : R.

(** Source for [aer_contact_penalty]: blueprint ct:new-maximum.
    The penalty is linear in scale on a finite strip. *)
Definition aer_contact_penalty (y : X * line) : line :=
  H A (P k T) y - d * y.2.

Variable b : R.
Hypothesis cz : compact (@setT Z).
Hypothesis ha : act A b.

(** Source for [aer_contact_penalty_continuous]: blueprint ct:new-maximum.
    The penalised potential remains jointly continuous. *)
Lemma aer_contact_penalty_continuous :
    continuous k -> 0 <= T -> continuous aer_contact_penalty.
Proof.
move=> ck tp.
have cf := @aer_contact_convolution_continuous R n Z j A b cj cz ha
  (P k T) (@aer_contact_potential_continuous R X k ck T tp).
move=> y; apply: (@continuousB R R^o (X * line)%type (H A (P k T))
  (fun y => d * y.2) y); first exact: cf.
apply: (@continuousM R (X * line)%type (fun _ => d) snd y).
- exact: cvg_cst.
- exact: second_projection_continuous.
Qed.

(** Source for [aer_contact_penalty_strict]: blueprint ct:new-maximum.
    The top endpoint contributes s times the convolution at T.
    The penalty dominates this term uniformly over the strip. *)
Theorem aer_contact_penalty_strict a p q (x : X) (s : R) :
    @aer_contact_heat R n a k p q ->
    0 < s -> a <= s -> s <= T -> `|s * H A k (x,T)| < d ->
    @aer_contact_strict_heat R n aer_contact_penalty x s.
Proof.
move=> heat sp as' st small.
have tp := ltW (lt_le_trans sp st).
have ck := @aer_contact_heat_continuous R n a k p q heat.
have ct := @aer_contact_convolution_time R n Z j A b cj cz ha k T x s ck tp sp.
have dt := has_real_curve_derivative_subtract ct
  (@scalar_slope_actual_derivative R d s).
exists (-(s * H A k (x,s)) - d), (fun i => H A (P (q i) T) (x,s)).
split; first exact dt.
split.
- rewrite (@aer_contact_convolution_laplacian R n Z j A b cj ha
    a k p q T s x heat sp as' st) mulrBr.
  rewrite ltr_norml in small; have := (andP small).1; by lra.
- move=> i; exists (fun h => H A (P (p i) T) (x + h *: e i,s)).
  have spatial (u v : X * line -> line) (h : R) :
      continuous u -> continuous v ->
      (forall y w t,
        der (fun r => u (y + r *: e i,w)) t (v (y + t *: e i,w))) ->
      der (fun t => H A (P u T) (x + t *: e i,s)) h
        (H A (P v T) (x + h *: e i,s)).
    move=> cu cv diff.
    apply: (@aer_contact_convolution_space R n Z j A b cj cz ha
      (P u T) (P v T) i x s h
      (@aer_contact_potential_continuous R X u cu T tp)
      (@aer_contact_potential_continuous R X v cv T tp)).
    move=> y t; exact (@aer_contact_potential_space R n u v i T s y t
      cu cv (ltW sp) st diff).
  have cp := @aer_contact_heat_first R n a k p q heat i.
  split.
  + move=> t.
    have h := has_real_curve_derivative_subtract
      (spatial k (p i) t ck cp (@aer_contact_heat_dx R n a k p q heat i))
      (@aer_contact_constant_derivative R (d*s) t).
    by rewrite subr0 in h.
  + have h := spatial (p i) (q i) 0 cp (@aer_contact_heat_second R n a k p q heat i)
      (@aer_contact_heat_dxx R n a k p q heat i).
    by rewrite scale0r addr0 in h.
Qed.
End Penalty.
