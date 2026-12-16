(** OpenAI (2026), Lemma 5.2.
    Level bounds up to the first crossing. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import InwardBarrier ExcessMaximum ExcessCrossing ExcessFuture.
From Federer Require Import ScalarAbsoluteValueCurve.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessLevels.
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

Variables (T a0 : R) (I : line -> line).
Local Notation level := (fun t => 2*t-L (I t)).
Hypotheses (env : aer_excess_envelope a b K h A I) (k2 : 2 <= K) (hp : 0 < h).

(** Source for [aer_excess_level_continuity]: blueprint
    eq:ex:future. The logarithm is taken at a positive value. *)
Lemma aer_excess_level_continuity t :
    path t -> {for t, continuous (level : line -> line)}.
Proof.
move=> it; apply: cvgB; first by apply: cvgM; [exact: cvg_cst|exact: cvg_id].
have ip := aer_excess_envelope_positive env hp it.
have di := scalar_slope_actual_derivative 1 (I t).
have same : (fun x : R => 1*x) = id by apply: funext=> x; rewrite mul1r.
rewrite same in di.
have cl : {for I t, continuous (L : line -> line)} :=
  real_derivative_continuous_at (aer_logarithmic_derivative di ip).
exact (@continuous_comp line line line I L t (aer_excess_continuous env it) cl).
Qed.

(** Source for [aer_excess_level_bounds]: blueprint
    eq:ex:dilations. Each future competitor is controlled
    by the same upper density. *)
Lemma aer_excess_level_bounds t :
    path t -> h <= E (2*b-a0) ->
    (forall u, path u -> A u <= E (2*u-a0)) -> a0 <= level t.
Proof.
move=> it small bound.
have le u x : t <= u -> x <= E (2*u-a0) ->
    factor t u*x <= E (2*t-a0).
  move=> tu high.
  apply: (le_trans (ler_wpM2l (ltW (real_exponential_positive laws _)) high)).
  rewrite -(real_exponential_add laws) real_exponential_order.
  have neg : t-u <= 0 by rewrite subr_le0.
  have step := ler_wnM2r neg k2; by lra.
rewrite lerBrDl addrC -lerBrDl -real_exponential_order
  (real_exponential_logarithm laws (aer_excess_envelope_positive env hp it)).
case: (aer_excess_attained env it)=> [->|[u [/andP[tu ub] ->]]].
- exact (le _ _ (andP it).2 small).
exact (le _ _ tu (bound _ (introT andP (conj (le_trans (andP it).1 tu) ub)))).
Qed.

(** Source for [aer_excess_level_start]: blueprint
    eq:ex:dilations. The comparison at the threshold
    loses only the logarithm of the dimensional constant. *)
Lemma aer_excess_level_start (C : R) :
    a <= b -> 0 < C -> E (2*a-a0) <= C*I a -> level a <= a0+L C.
Proof.
move=> ab cp lower.
have ip := aer_excess_envelope_positive env hp (introT andP (conj (lexx _) ab)).
rewrite -(real_logarithm_order (real_exponential_positive laws _) (mulr_gt0 cp ip))
  (real_logarithm_exponential laws) (real_logarithm_product cp ip) in lower.
by lra.
Qed.

(** Source for [aer_excess_level_stop]: blueprint
    eq:ex:future. The artificial endpoint has level above
    T/2. Stop at the first hit of T/2. *)
Theorem aer_excess_level_stop :
    a <= b -> level a < T/2 -> h <= E (2*b-T/2) ->
    A b <= h -> exists v, [ /\ a < v <= b, level v = T/2 &
      forall t, a <= t <= v -> E (2*t-T/2) <= I t ].
Proof.
move=> ab start upper last.
have end0 : path b by rewrite ab lexx.
have eqn : I b = h.
  have le := aer_excess_end env end0.
  rewrite subrr mulr0 (real_exponential_zero laws) mul1r in le.
  have fixed : I b <= h.
    case: (aer_excess_attained env end0)=> [->|[u [/andP[bu ub] ->]]].
    - by rewrite subrr mulr0 (real_exponential_zero laws) mul1r.
    have -> : u = b by apply/eqP; rewrite eq_le ub bu.
    by rewrite subrr mulr0 (real_exponential_zero laws) mul1r.
  by apply/eqP; rewrite eq_le fixed le.
have high : T/2 <= level b.
  have le := upper.
  rewrite -(real_logarithm_order hp (real_exponential_positive laws _))
    (real_logarithm_exponential laws) in le.
  by rewrite eqn; lra.
have [v [iv hit early]] := aer_excess_first_crossing ab
  (fun t it => @aer_excess_level_continuity t it) start high.
exists v; split=> // t /andP[at0 tv].
have it := introT andP (conj at0 (le_trans tv (andP iv).2)).
have ip := aer_excess_envelope_positive env hp it.
rewrite -(real_logarithm_order (real_exponential_positive laws _) ip)
  (real_logarithm_exponential laws).
case: (eqVneq t v)=> [->|ne]; first by lra.
have lt := early t (ltac:(by rewrite at0 lt_neqAle ne tv)).
by lra.
Qed.
End ExcessLevels.
