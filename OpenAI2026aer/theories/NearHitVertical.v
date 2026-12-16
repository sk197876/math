(** OpenAI (2026), Proposition 4.3. The two derivative
    inequalities on the interval above a contact. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import InwardCalculus NearHitScalar NearHitComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section NearHitVertical.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

(** Source for [aer_near_hit_first]: blueprint ct:separated,
    before eq:ct:nearhit-cost. Only the sign at the initial
    point is needed here. *)
Lemma aer_near_hit_first (M P Q F C c s : R) :
  1 <= C -> 0 <= Q -> c <= 1/2 -> 0 <= F -> F <= P ->
  0 <= 2*M-P-C*Q+c*F -> 0 <= s^+2*M.
Proof.
move=> c1 qp cf fp le sign.
have hi := @aer_near_hit_source R C c M P Q F c1 qp cf fp le.
by apply: mulr_ge0 (sqr_ge0 _) _; lra.
Qed.

(** Source for [aer_near_hit_derivatives]: blueprint
    eq:ct:nearhit-bank and eq:ct:nearhit-surplus. Here H is
    the margin in the localised source. The error in the
    derivative of A uses at most t H of this margin. *)
Lemma aer_near_hit_derivatives (M P Q F C c H t a z w : R) :
  1 <= C -> 0 <= Q -> c <= 1/2 -> 0 <= F -> F <= P ->
  0 <= c -> 0 <= H -> 0 < t ->
  t*(2*M-P-H) <= a -> z = t*(2*M-P-C*Q+c*F-H) ->
  w <= -(t*(c*F)) ->
  z+w <= a /\ t*(z+w) <= 2*(t^+2*M).
Proof.
move=> c1 qp cf fp le cp hp tp al -> wh.
have cq := mulr_ge0 (le_trans ler01 c1) qp.
have tcq := mulr_ge0 (ltW tp) cq.
have tcf := mulr_ge0 (ltW tp) (mulr_ge0 cp fp).
have hi := @aer_near_hit_source R C c M P Q F c1 qp cf fp le.
have small : 2*M-P-C*Q+c*F-H <= 2*M by lra.
have slope := ler_wpM2l (ltW tp) small.
split; first by nra.
have eqn : 2*(t^+2*M) = t*(t*(2*M)) by ring.
by rewrite eqn (ler_pM2l tp); lra.
Qed.

Variables (M P Q F H Z W : R -> R) (C c s rho : R).
Local Notation A := (fun t => t^+2*M t).
Local Notation L t := (2*M t-P t-C*Q t+c*F t).

(** Source for [aer_near_hit_vertical]: blueprint
    eq:ct:nearhit-bank and eq:ct:nearhit-surplus. Take M, P, Q
    and F to be the averages of the mass error, the tilt, the
    curvature term and the far tilt. No derivative of the last
    term is required for the comparison. *)
Theorem aer_near_hit_vertical :
  1 <= C -> 0 <= c <= 1/2 -> 0 < s -> s <= rho ->
  0 <= L s -> Z s = 0 ->
  (forall t, s <= t <= rho ->
    [ /\ 0 <= Q t, 0 <= F t <= P t, 0 <= H t, 0 <= Z t & 0 <= W t ]) ->
  (forall t, s <= t <= rho ->
    [ /\ (exists a, D A t a /\ t*(2*M t-P t-H t) <= a),
      D Z t (t*(L t-H t)) &
      exists w, D W t w /\ w <= -(t*(c*F t)) ]) ->
  forall v, s <= v <= rho -> Z v-W s <= A v /\
    s^+2*A v <= v^+2*(A rho+W s).
Proof.
move=> c1 /andP[cp cf] sp sr init start pos slope.
have [qp /andP[fp le] _ _ _] := pos s (introT andP (conj (lexx _) sr)).
have base := @aer_near_hit_first (M s) (P s) (Q s) (F s) C c s c1 qp cf fp le init.
apply: (@aer_near_hit_comparison R A Z W s rho sp sr base start).
- by move=> t it; have [_ _ _ zp wp] := pos t it.
move=> t it.
have [qt /andP[ft pt] ht _ _] := pos t it.
have [[a [da low]] dz [w [dw high]]] := slope t it.
have tp := lt_le_trans sp (andP it).1.
have [inc up] := @aer_near_hit_derivatives (M t) (P t) (Q t) (F t) C c (H t)
  t a (t*(L t-H t)) w c1 qt cf ft pt cp ht tp low erefl high.
by exists a,(t*(L t-H t)),w.
Qed.
End NearHitVertical.
