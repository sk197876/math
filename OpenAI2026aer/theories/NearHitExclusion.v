(** OpenAI (2026), Proposition 4.3. Exclusion of a hit
    at a scale between s and a fixed multiple of s. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import InwardCalculus NearHitScalar NearHitInterval
  NearHitComparison NearHitVertical.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section NearHitExclusion.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

(** Source for [aer_near_hit_outer]: blueprint
    eq:ct:nearhit-surplus. Here H bounds the quotient v/s,
    q times I pays for the error at the first scale, and
    the same quantity bounds the mass at the top. *)
Lemma aer_near_hit_outer (s v I q H c A B W : R) :
  0 < s -> 0 <= v -> v <= H*s -> 0 <= I -> 0 <= q ->
  2*q*H^+2 <= c -> W <= q*I -> B <= q*I ->
  s^+2*A <= v^+2*(B+W) -> A <= c*I.
Proof.
move=> sp vp vh ip qp small pay top le.
have high : B+W <= 2*q*I by lra.
have cap := le_trans le (ler_wpM2l (sqr_ge0 v) high).
have nn := mulr_ge0 (mulr_ge0 (ler0n R 2) qp) ip.
have raised := ler_wpM2r nn (lerXn2r 2 vp (le_trans vp vh) vh).
have low := le_trans cap raised.
have eqn : (H*s)^+2 * (2*q*I) = s^+2*(2*q*H^+2*I) by ring.
rewrite eqn (ler_pM2l (exprn_gt0 2 sp)) in low.
exact (le_trans low (ler_wpM2r ip small)).
Qed.

Variables (M P Q F H Z W : R -> R) (C c s rho : R).
Local Notation A t := (t^+2*M t).
Local Notation L := (fun t => 2*M t-P t-C*Q t+c*F t).
Variables (v E K beta theta B Cs T q : R).
Local Notation w := (v + theta*v).
Local Notation I := (v^+2*E).

(** Source for [aer_near_hit_exclusion]: blueprint ct:separated,
    last paragraph after eq:ct:nearhit-surplus. The only lower
    bound at v is E <= B + P(v) + Q(v). In particular no upper
    bound at the current mesh point enters the scalar step. *)
Theorem aer_near_hit_exclusion :
  1 <= C -> 0 <= c <= 1/2 -> 0 < s -> s <= v -> w <= rho ->
  0 <= L s -> Z s = 0 ->
  (forall t, s <= t <= rho ->
    [ /\ 0 <= Q t, 0 <= F t <= P t, 0 <= H t, 0 <= Z t & 0 <= W t ]) ->
  (forall t, s <= t <= rho ->
    [ /\ (exists a, D (fun r => A r) t a /\ t*(2*M t-P t-H t) <= a),
      D Z t (t*(L t-H t)) &
      exists b, D W t b /\ b <= -(t*(c*F t)) ]) ->
  0 < E -> 0 <= K -> 0 < beta -> 0 < theta <= 1/8 ->
  8*beta*(Cs+1) = 1 -> K*theta <= beta/2 ->
  E <= B+(P v+Q v) -> B <= Cs*(P v+Q v)+E/2 ->
  (forall r, v <= r <= w -> exists d, D L r d /\ r*d <= K*E) ->
  1 <= T -> 0 <= q -> 2*q*T^+2 <= beta*theta/8 ->
  W s <= q*I -> A rho <= q*I ->
  T*s < v.
Proof.
move=> c1 /andP[cp cf] sp sv wr init start pos diff ep kp bp /andP[tp th]
  bc kt low high slope big qp small pay top.
have vp := lt_le_trans sp sv.
have vw : v <= w by rewrite lerDl (mulr_ge0 (ltW tp) (ltW vp)).
have sr := le_trans sv (le_trans vw wr).
have vr : s <= v <= rho by rewrite sv (le_trans vw wr).
have ip := ltW (mulr_gt0 (exprn_gt0 2 vp) ep).
have [before after] := @aer_near_hit_vertical R M P Q F H Z W C c s rho
  c1 (introT andP (conj cp cf)) sp sr init start pos diff v vr.
have [pv /andP[fv pf] _ _ _] := pos v vr.
have source := @aer_near_hit_source R C c (M v) (P v) (Q v) (F v) c1 pv cf fv pf.
have bound : q <= beta*theta/4.
  have le := ler_wpM2l (mulr_ge0 (ler0n R 2) qp) (exprn_ege1 2 big).
  by lra.
have reserve : Z v-beta*theta/4*I <= A v.
  apply: le_trans _ before.
  by rewrite lerD2l lerN2; exact (le_trans pay (ler_wpM2r ip bound)).
have dz r (it : v <= r <= w) : exists d, D Z r d /\ d <= r*L r.
  have /andP[rv rw] := it.
  have it' : s <= r <= rho by rewrite (le_trans sv rv) (le_trans rw wr).
  have [_ _ hr _ _] := pos r it'.
  have [_ der _] := diff r it'.
  exists (r*(L r-H r)); split=> //.
  by rewrite (ler_pM2l (lt_le_trans vp rv)) lerBlDr lerDl.
have [_ _ _ zw _] := pos w (introT andP (conj (le_trans sv vw) wr)).
have gain := @aer_near_hit_mass R L Z v E K beta theta vp ep kp bp tp kt slope
  Cs (P v+Q v) B (M v) bc th low high source dz zw reserve.
rewrite ltNge; apply/negP=> early.
have upper := @aer_near_hit_outer s v I q T (beta*theta/8) (A v) (A rho)
  (W s) sp (ltW vp) early ip qp small pay top after.
by move: gain; rewrite ltNge upper.
Qed.
End NearHitExclusion.
