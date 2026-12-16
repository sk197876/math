(** OpenAI (2026), Section 5. The first merger time. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessMaximum.

From OpenAI2026aer Require Import ExcessCrossing ExcessMergePair.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessMergeTime.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).



Variables (l r : R) (G : line -> line).
Local Notation stage := (fun t => l <= t <= r).
Hypotheses (lr : l <= r) (cg : forall t, stage t -> {for t, continuous G}).

Local Lemma excess_merge_level a :
    (forall t, stage t -> G t < a) \/
    exists v, [ /\ stage v, a <= G v &
      forall t, l <= t < v -> G t < a ].
Proof.
case: (leP a (G l))=> low.
- right; exists l; split=> //; first by rewrite lexx lr.
  by move=> t /andP[lt0 tl]; have := le_lt_trans lt0 tl; rewrite ltxx.
case: (pselect (forall t, stage t -> G t < a))=> [done0|bad]; first by left.
move/existsNP: bad=> [u /not_implyP[hu not0]].
have le : a <= G u by rewrite leNgt; apply/negP.
have [v [/andP[lv vu] hit before]] := aer_excess_first_crossing (andP hu).1
  (fun t it => @cg t (introT andP (conj (andP it).1 (le_trans (andP it).2 (andP hu).2))))
  low le.
by right; exists v; split=> //; [rewrite (ltW lv) (le_trans vu (andP hu).2)|rewrite hit].
Qed.

Variables (X : eqType) (W : seq X) (d : X -> X -> R).
Local Notation apart t :=
  (forall x y, x \in W -> y \in W -> x != y -> G t < d x y).

(** Source for [aer_excess_merge_time]: blueprint eq:ex:merge-rule.
    A merger at the initial time is allowed. At every
    later first merger the old configuration satisfies
    the weak separation inequalities at the endpoint. *)
Theorem aer_excess_merge_time :
    (forall t, stage t -> apart t) \/
    exists v x y, [ /\ stage v, x \in W, y \in W, x != y &
      d x y <= G v /\ (forall t, l <= t < v -> apart t) /\
      (l < v -> forall p q, p \in W -> q \in W -> p != q -> G v <= d p q) ].
Proof.
case: (@aer_excess_merge_pair R X W d)=> [same|[x [y [wx wy ne best]]]].
- left=> t it p q wp wq neq.
  by rewrite (same p q wp wq) eqxx in neq.
case: (leP (d x y) (G l))=> low.
- right; exists l,x,y; split=> //; first by rewrite lexx lr.
  split=> //; split; last by rewrite ltxx.
  by move=> t /andP[lt0 tl]; have := le_lt_trans lt0 tl; rewrite ltxx.
case: (@excess_merge_level (d x y))=> [full|[v [iv hit before]]].
- left=> t it p q wp wq neq; exact (lt_le_trans (full _ it) (best _ _ wp wq neq)).
have [u [/andP[lu uv] eqn older]] := aer_excess_first_crossing (andP iv).1
  (fun t it => @cg t (introT andP (conj (andP it).1 (le_trans (andP it).2 (andP iv).2))))
  low hit.
right; exists u,x,y; split=> //.
- by rewrite (ltW lu) (le_trans uv (andP iv).2).
split; first by rewrite eqn.
split.
- move=> t it p q wp wq neq; exact (lt_le_trans (older _ it) (best _ _ wp wq neq)).
by move=> _ p q wp wq neq; rewrite eqn; exact (best _ _ wp wq neq).
Qed.
End ExcessMergeTime.
