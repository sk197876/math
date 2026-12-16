(** OpenAI (2026), Proposition 4.3. Consequences of
    the cumulative sign on a short interval beyond a hit. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import InwardCalculus NearHitScalar.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section NearHitInterval.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

Variables (L Z : R -> R) (v E K beta theta : R).
Local Notation w := (v + theta*v).
Local Notation unit := (v^+2*E).
Hypotheses (vp : 0 < v) (ep : 0 < E) (kp : 0 <= K)
  (bp : 0 < beta) (tp : 0 < theta) (kt : K*theta <= beta/2).
Hypothesis slope : forall r, v <= r <= w ->
  exists d, D L r d /\ r*d <= K*E.

(** Source for [aer_near_hit_interval]: blueprint ct:separated,
    after eq:ct:nearhit-bank. The slope estimate is required
    only beyond the hit, including its initial point. *)
Lemma aer_near_hit_interval (r : R) :
  L v <= -beta*E -> v <= r <= w -> L r <= -(beta*E)/2.
Proof.
move=> sign /andP[vr rw].
have limit : L r - L v <= K*E/v*(r-v).
  apply: (@aer_upper_slope R L v r _ vr)=> x /andP[vx xr].
  have [d [df high]] := @slope x (introT andP (conj vx (le_trans xr rw))).
  exists d; split=> //.
  rewrite ler_pdivlMr //.
  case: (leP 0 d)=> dp.
  - rewrite mulrC; exact (le_trans (ler_wpM2r dp vx) high).
  exact (le_trans (mulr_le0_ge0 (ltW dp) (ltW vp)) (mulr_ge0 kp (ltW ep))).
have err : K*E/v*(r-v) <= beta*E/2.
  have le : r-v <= theta*v by lra.
  have nn := divr_ge0 (mulr_ge0 kp (ltW ep)) (ltW vp).
  apply: le_trans (ler_wpM2l nn le) _.
  rewrite [theta*v]mulrC mulrA divfK ?gt_eqF //.
  by have := ler_wpM2r (ltW ep) kt; nra.
by lra.
Qed.

(** Source for [aer_near_hit_reserve]: blueprint ct:separated,
    after eq:ct:nearhit-bank. Only the sign at the right
    endpoint is used. There is no sign condition on Z'. *)
Theorem aer_near_hit_reserve :
  (forall r, v <= r <= w -> exists d, D Z r d /\ d <= r*L r) ->
  0 <= Z w -> L v <= -beta*E -> beta*theta/2*unit <= Z v.
Proof.
move=> dz zw sign.
have vw : v <= w by rewrite lerDl (mulr_ge0 (ltW tp) (ltW vp)).
have dec : Z w-Z v <= v*(-(beta*E)/2)*(w-v).
  apply: (@aer_upper_slope R Z v w _ vw)=> r it.
  have [d [df le]] := dz r it.
  exists d; split=> //.
  apply: (le_trans le).
  have vr := (andP it).1.
  have rp := le_trans (ltW vp) vr.
  apply: (le_trans (ler_wpM2l rp (aer_near_hit_interval sign it))).
  have neg : -(beta*E)/2 <= 0 by have := mulr_gt0 bp ep; lra.
  exact (ler_wnM2r neg vr).
have eqn : v*(-(beta*E)/2)*(w-v) = -(beta*theta/2*unit) by rewrite expr2; ring.
by rewrite eqn in dec; lra.
Qed.

(** Source for [aer_near_hit_mass]: blueprint ct:separated,
    after eq:ct:nearhit-bank. Combine the scalar estimate
    and the lower bound on the cumulative signed mass. *)
Theorem aer_near_hit_mass (C B M P : R) :
  8*beta*(C+1) = 1 -> theta <= 1/8 ->
  E <= M+B -> M <= C*B + E/2 -> L v <= 2*P-B/2 ->
  (forall r, v <= r <= w -> exists d, D Z r d /\ d <= r*L r) ->
  0 <= Z w -> Z v - beta*theta/4*unit <= v^+2*P ->
  beta*theta/8*unit < v^+2*P.
Proof.
move=> bc th low high source dz zw reserve.
case: (ltP (beta*theta/8*unit) (v^+2*P))=> // small.
have ps : P <= (beta*theta/8)*E.
  by rewrite mulrCA (ler_pM2l (exprn_gt0 2 vp)) in small.
have sign := aer_near_hit_negative bp bc th (ltW ep) low high source ps.
have gain := aer_near_hit_reserve dz zw sign.
have pos := mulr_gt0 (mulr_gt0 bp tp) (mulr_gt0 (exprn_gt0 2 vp) ep).
by nra.
Qed.
End NearHitInterval.
