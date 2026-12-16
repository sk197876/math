(** OpenAI (2026), Lemma 5.2 and Proposition 5.4.
    The logarithmic speed of the envelope. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison ExcessRoof ExcessFuture ExcessFree ExcessSlope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessSpeed.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables (a b K h : R) (A : line -> line).
Local Notation path t := (a <= t <= b).
Local Notation factor t v := (E (K*(t-v))).
Local Notation endp t := (factor t b * h).
Local Notation F := (fun t => E (-K*t)*A t).
Local Notation c := (E (-K*b)*h).

Variable I : line -> line.
Hypothesis env : aer_excess_envelope a b K h A I.

(** Source for [aer_excess_envelope_growth]: blueprint
    eq:ex:derivatives. Removing the exponential factor
    leaves a nonincreasing function. *)
Lemma aer_excess_envelope_growth x y :
    path x -> path y -> x <= y -> I y <= E (K*(y-x))*I x.
Proof.
move=> ix iy xy.
have le : E (-K*y)*I y <= E (-K*x)*I x.
  case: (aer_excess_future_drop xy (aer_excess_envelope_roof env ix)
    (aer_excess_envelope_roof env iy))=> [->|[v [_ _ lt _]]].
  - exact (lexx _).
  exact (ltW lt).
rewrite -(ler_pM2l (real_exponential_positive laws (-K*y))) [leRHS]mulrA
  -(real_exponential_add laws).
by have -> : -K*y+K*(y-x) = -K*x by ring.
Qed.

Variables (C : R) (dA : R -> R).
Hypotheses (kn : 0 <= K) (hp : 0 < h) (cn : 0 <= C)
  (da : forall t, path t -> diff A t (dA t))
  (low : forall t, path t -> -C*I t <= dA t).
Local Notation level := (fun t => 2*t-L (I t)).
Local Notation speed := (2+K+C).

(** Source for [aer_excess_envelope_increment]: blueprint
    eq:ex:derivatives. The mass derivative controls the
    increase of the level, and the future weights control
    its decrease. *)
Lemma aer_excess_envelope_increment x y :
    path x -> path y -> x <= y ->
    level y-level x <= (2+C)*(y-x) /\ level x-level y <= K*(y-x).
Proof.
move=> ix iy xy.
have [ax xb] := andP ix; have [ay yb] := andP iy.
have sub t (it : x <= t <= y) : path t.
  exact (introT andP (conj (le_trans ax (andP it).1) (le_trans (andP it).2 yb))).
have inc t (it : x <= t < y) : path t :=
  sub t (introT andP (conj (andP it).1 (ltW (andP it).2))).
split.
- apply: (@aer_excess_level_increment R x y K C I A dA xy kn cn
    (fun t it => aer_excess_envelope_positive env hp (sub _ it))
    (fun t it => aer_excess_continuous env (sub _ it))
    (fun t it => @low _ (inc _ it)))=> t it.
  have dt := @da _ (inc _ it).
  apply: (@aer_excess_tangent_exists R x y K t I A (dA t)
    (aer_excess_envelope_positive env hp (inc _ it)) dt
    (fun u iu => aer_excess_envelope_order env (sub _ iu)))=> ne.
  have [r [rp free]] := aer_excess_free_interval env (inc _ it)
    (real_derivative_continuous_at dt) ne.
  exists r; split=> // u iu; exact (free u (sub _ iu)).
have bound := aer_excess_envelope_growth ix iy xy.
have xp := aer_excess_envelope_positive env hp ix.
have yp := aer_excess_envelope_positive env hp iy.
have ep := real_exponential_positive laws (K*(y-x)).
rewrite -(real_logarithm_order yp (mulr_gt0 ep xp)) (real_logarithm_product ep xp)
  (real_logarithm_exponential laws) in bound.
by lra.
Qed.

(** Source for [aer_excess_envelope_speed]: blueprint
    eq:ex:derivatives and eq:pk:regular-path. Both the
    level and the logarithm of the envelope are Lipschitz. *)
Theorem aer_excess_envelope_speed x y :
    path x -> path y ->
    `|level x-level y| <= speed* `|x-y| /\
    `|L (I x)-L (I y)| <= speed* `|x-y|.
Proof.
move=> ix iy.
have inc u v (iu : path u) (iv : path v) (uv : u <= v) :
    `|level v-level u| <= speed* `|v-u| /\
    `|L (I v)-L (I u)| <= speed* `|v-u|.
  have [up down] := aer_excess_envelope_increment iu iv uv.
  have pos : 0 <= v-u by rewrite subr_ge0.
  have ck := mulr_ge0 kn pos; have cc := mulr_ge0 cn pos.
  rewrite (ger0_norm pos) !mulrDl !ler_norml.
  rewrite mulrDl in up.
  by split; apply/andP; split; lra.
case: (leP y x)=> yx; first exact (inc y x iy ix yx).
by rewrite [`|level x-level y|]distrC [`|x-y|]distrC
  [`|L (I x)-L (I y)|]distrC; exact (inc x y ix iy (ltW yx)).
Qed.
End ExcessSpeed.
