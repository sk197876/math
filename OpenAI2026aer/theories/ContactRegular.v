(** OpenAI (2026), Lemma 4.1. Continuous sums of translates
    of a scalar kernel. Use expanding rectangles to pass from
    the uniform tail estimate to local uniform convergence. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps MetricProductBackground
  RealCurveDerivativeUP RealCurveDerivativeLaws RealDerivativeContinuity
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  ScalarAbsoluteValueCurve FlatPolynomialPositiveDifferential
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound.
From OpenAI2026aer Require Import ContactSeries ContactSeriesDerivative
  ContactTail ContactPotential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Regular.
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

(** Source for [aer_contact_periodisation]: blueprint ct:new-periodised.
    The limit is uniform on every bounded rectangle. *)
Definition aer_contact_periodisation (k : R -> R -> R) (f : line * line -> line) :=
  forall L, a <= L -> aer_contact_uniform (part k) (box L) f.

(** Source for [aer_contact_rectangle]: blueprint ct:new-periodised.
    Around any pair of arguments one of the rectangles
    contains the open unit ball. *)
Lemma aer_contact_rectangle (x s : R) :
    0 < a -> exists L, a <= L /\ forall y t,
      `|x-y| < 1 -> `|s-t| < 1 -> box L (y,t).
Proof.
move=> ap.
exists (a+`|x|+`|s|+1).
have xp := normr_ge0 x; have sp := normr_ge0 s.
split; first by lra.
move=> y t; rewrite !ltr_norml=> /andP[lo hi] /andP[lt ht].
have [lx ux] : -`|x| <= x /\ x <= `|x| by apply/andP; rewrite -ler_norml.
have [ls us] : -`|s| <= s /\ s <= `|s| by apply/andP; rewrite -ler_norml.
by split; rewrite /= ler_norml; apply/andP; split; lra.
Qed.

(** Source for [aer_contact_part_continuous]: blueprint ct:new-periodised.
    Each partial sum is a finite sum of continuous translates. *)
Lemma aer_contact_part_continuous (k : R -> R -> R) :
    continuous (fun p : line * line => (k p.1 (floor p.2) : line)) ->
    forall n, continuous (part k n).
Proof.
move=> ck.
have cv (c : R) :
    continuous (fun p : line * line => (k (p.1 + c) (floor p.2) : line)).
  have shift : continuous (fun p : line * line => ((p.1+c : line),p.2)).
    apply: topological_pair_continuous; last exact: second_projection_continuous.
    move=> p; exact (@continuousD R R^o (line * line)%type fst (fun _ => c) p
      (@first_projection_continuous line line p)
      (@cst_continuous (line * line)%type line c p)).
  move=> p; exact (@continuous_comp (line * line)%type (line * line)%type
    line (fun p => (p.1+c,p.2)) (fun p => k p.1 (floor p.2))
    p (shift p) (ck _)).
move=> n.
pose g (i : 'I_n) (p : line * line) :=
  k (p.1 + i.+1%:R * l) (floor p.2) + k (p.1 - i.+1%:R * l) (floor p.2).
have cf : continuous (fun p => (\sum_i g i p : R^o)).
  apply: continuous_big; first exact: add_continuous.
  move=> i _ p.
  exact (@continuousD R R^o (line * line)%type
    (fun p => k (p.1+i.+1%:R * l) (floor p.2))
    (fun p => k (p.1-i.+1%:R * l) (floor p.2)) p
    (cv (i.+1%:R * l) p) (cv (-(i.+1%:R * l)) p)).
move=> p; exact (@continuousD R R^o (line * line)%type
  (fun p => k p.1 (floor p.2)) (fun p => \sum_i g i p) p (ck p) (cf p)).
Qed.

Hypothesis ap : 0 < a.

(** Source for [aer_contact_periodisation_exists]: blueprint ct:new-periodised.
    Quadratic decay suffices for existence of the periodisation. *)
Theorem aer_contact_periodisation_exists k :
    0 < l -> aer_contact_decay k -> exists f, aer_contact_periodisation k f.
Proof.
move=> lp decay.
have cover (p : line * line) :
    exists U : set (line * line), U p /\ aer_contact_tail (part k) U.
  have [L [al interior]] := aer_contact_rectangle p.1 p.2 ap.
  exists (box L); split.
  - have h := interior p.1 p.2.
    by rewrite !subrr normr0 ltr01 in h; exact (h isT isT).
  - exact (@aer_contact_partial_tail R a l L k ap lp al decay).
have [f [_ uniform]] := @aer_contact_tail_limit R (line * line)%type (part k) cover.
exists f=> L al; apply: uniform.
exact (@aer_contact_partial_tail R a l L k ap lp al decay).
Qed.

Variables (k : R -> R -> R) (f : line * line -> line).
Hypothesis uniform : aer_contact_periodisation k f.

(** Source for [aer_contact_periodisation_point]: blueprint ct:new-periodised.
    At each point the symmetric partial sums have the given limit. *)
Lemma aer_contact_periodisation_point (x s : R) :
    aer_contact_limit (fun i => part k i (x,s)) (f (x,s)).
Proof.
have [L [al interior]] := aer_contact_rectangle x s ap.
have h := interior x s; rewrite !subrr normr0 ltr01 in h.
move=> e ep; have [n bound] := @uniform L al e ep.
exists n=> i ni; exact (bound i ni (x,s) (h isT isT)).
Qed.

(** Source for [aer_contact_periodisation_continuous]: blueprint ct:new-periodised.
    Uniform convergence locally suffices for joint continuity. *)
Theorem aer_contact_periodisation_continuous :
    continuous (fun p : line * line => (k p.1 (floor p.2) : line)) ->
    continuous f.
Proof.
move=> ck.
apply: (@aer_contact_uniform_continuous R (line * line)%type (part k) f
  (@aer_contact_part_continuous k ck))=> [[x s]].
have [L [al interior]] := aer_contact_rectangle x s ap.
exists (box L); split; last exact: uniform.
apply/(metricType_numDomainType.nbhs_mdistP ((x,s) : Y) (box L)).
exists 1; first exact: ltr01.
move=> [y t] h.
change (is_true (Order.max `|x-y| `|s-t| < 1)) in h.
rewrite gt_max in h; exact (interior y t (andP h).1 (andP h).2).
Qed.
End Regular.
