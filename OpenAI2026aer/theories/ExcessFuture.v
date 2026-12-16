(** OpenAI (2026), Lemma 5.2.
    The future envelope in logarithmic time. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import RadialDifferentiation ExcessRoof.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessFuture.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables (a b K h : R) (A : line -> line).
Local Notation path t := (a <= t <= b).
Local Notation factor t v := (E (K*(t-v))).
Local Notation w t v := (factor t v * A (v%R)).
Local Notation endp t := (factor t b * h).
Local Notation F := (fun t => E (-K*t)*A t).
Local Notation c := (E (-K*b)*h).

(** Source for [aer_excess_envelope]: blueprint eq:ex:future.
    The parameter h is the artificial endpoint value. *)
Record aer_excess_envelope (I : line -> line) : Prop := {
  aer_excess_end : forall t, path t -> endp t <= I t;
  aer_excess_later : forall t v, path t -> t <= v <= b -> w t v <= I t;
  aer_excess_attained : forall t, path t -> I t = endp t \/
    exists v, t <= v <= b /\ I t = w t v;
  aer_excess_continuous : forall t, path t -> {for t, continuous I}
}.

Local Lemma split_scale (t v x : R) :
    factor t v * x = E (K*t)*(E (-K*v)*x).
Proof.
by rewrite mulrA -(real_exponential_add laws) mulrBr mulNr.
Qed.

(** Source for [aer_excess_envelope_exists]: blueprint
    eq:ex:future. The common exponential factor restores
    the original weights after taking the maximum. *)
Theorem aer_excess_envelope_exists :
    a <= b -> (forall t, path t -> {for t, continuous A}) ->
    exists I, aer_excess_envelope I.
Proof.
move=> ab ca.
have cf t (it : path t) : {for t, continuous (F : line -> line)}.
  apply: cvgM; last exact (ca _ it).
  exact (real_derivative_continuous_at (aer_inward_exponential_derivative (-K) t)).
have [H [top ch]] := @aer_excess_future_exists R F a b c ab cf.
exists (fun t => E (K*t)*H t); constructor.
- move=> t it; have [le _ _] := top t it.
  rewrite split_scale.
  exact (ler_wpM2l (ltW (real_exponential_positive laws _)) le).
- move=> t v it iv; have [_ le _] := top t it.
  rewrite split_scale.
  exact (ler_wpM2l (ltW (real_exponential_positive laws _)) (le _ iv)).
- move=> t it; have [_ _ [eqn|[v [iv eqn]]]] := top t it.
  + by left; rewrite split_scale eqn.
  by right; exists v; split=> //; rewrite split_scale eqn.
move=> t it; apply: cvgM; last exact (ch _ it).
exact (real_derivative_continuous_at (aer_inward_exponential_derivative K t)).
Qed.

Variable I : line -> line.
Hypothesis env : aer_excess_envelope I.

(** Source for [aer_excess_envelope_roof]: blueprint eq:ex:future.
    Remove the common exponential factor at any later time. *)
Lemma aer_excess_envelope_roof t :
    path t -> aer_excess_future_maximum F c b t (E (-K*t)*I t).
Proof.
move=> it.
have ep := real_exponential_positive laws (K*t).
have same : E (K*t)*(E (-K*t)*I t) = I t.
  by rewrite mulrA -(real_exponential_add laws) mulNr addrN
    (real_exponential_zero laws) mul1r.
split.
- rewrite -(ler_pM2l ep) same.
  have le := aer_excess_end env it; by rewrite split_scale in le.
- move=> v iv; rewrite -(ler_pM2l ep) same.
  have le := aer_excess_later env it iv; by rewrite split_scale in le.
case: (aer_excess_attained env it)=> [eqn|[v [iv eqn]]].
- left; apply: (mulfI (lt0r_neq0 ep)); by rewrite same eqn split_scale.
by right; exists v; split=> //; apply: (mulfI (lt0r_neq0 ep)); rewrite same eqn split_scale.
Qed.

(** Source for [aer_excess_envelope_order]: blueprint eq:ex:bank.
    The present mass is among the competitors. *)
Lemma aer_excess_envelope_order t : path t -> A t <= I t.
Proof.
move=> it.
have le := aer_excess_later env it (introT andP (conj (lexx t) (andP it).2)).
by rewrite subrr mulr0 (real_exponential_zero laws) mul1r in le.
Qed.

(** Source for [aer_excess_envelope_positive]: blueprint eq:ex:future.
    The floor gives strict positivity at every scale. *)
Lemma aer_excess_envelope_positive t : 0 < h -> path t -> 0 < I t.
Proof.
move=> hp it; exact (lt_le_trans (mulr_gt0 (real_exponential_positive laws _) hp)
  (aer_excess_end env it)).
Qed.

(** Source for [aer_excess_envelope_history]: blueprint
    eq:pk:envelope-history. Either a maximiser lies in
    the observed interval, or the same competitor is
    available with greater weight at its right endpoint. *)
Theorem aer_excess_envelope_history (u t : R) :
    0 <= K -> 0 < h -> path u -> path t -> u <= t ->
    I u <= I t \/ exists v, u <= v <= t /\ I u <= A v.
Proof.
move=> kn hp iu it ut.
have carry v (tv : t <= v) x (same : I u = factor u v*x) (le : factor t v*x <= I t) :
    I u <= I t.
  have eqn : I u = factor u t*(factor t v*x).
    rewrite same mulrA -(real_exponential_add laws) -mulrDr.
    by rewrite addrA subrK.
  have small : factor u t <= 1.
    rewrite -[1](real_exponential_zero laws) real_exponential_order.
    by apply: mulr_ge0_le0=> //; rewrite subr_le0.
  rewrite eqn.
  apply: (le_trans (ler_wpM2l (ltW (real_exponential_positive laws _)) le)).
  exact (ler_piMl (ltW (aer_excess_envelope_positive hp it)) small).
case: (aer_excess_attained env iu)=> [eqn|[v [iv eqn]]].
- by left; exact (carry b (andP it).2 h eqn (aer_excess_end env it)).
case: (leP t v)=> tv.
- left; exact (carry v tv (A v) eqn
    (aer_excess_later env it (introT andP (conj tv (andP iv).2)))).
right; exists v; split; first by rewrite (andP iv).1 (ltW tv).
have pos := aer_excess_envelope_positive hp iu.
rewrite eqn -[0](mulr0 (factor u v)) (ltr_pM2l (real_exponential_positive laws _)) in pos.
have small : factor u v <= 1.
  rewrite -[1](real_exponential_zero laws) real_exponential_order.
  by apply: mulr_ge0_le0=> //; rewrite subr_le0 (andP iv).1.
rewrite eqn; exact (ler_piMl (ltW pos) small).
Qed.
End ExcessFuture.
