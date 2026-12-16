(** OpenAI (2026), Lemma 5.2. The interval of available dilations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import ExcessComparison ExcessPayment ExcessRatio ExcessFuture.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessRootScale.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables (a b T K P r : R) (m : nat).
Local Notation cap := (fun t => E (2*t-T-m%:R*t+P)).
Local Notation floor := (fun t => E (2*t-T/2)).
Local Notation path := (fun t => a <= t <= b).
Hypotheses (tp : 0 < T) (k2 : 2 <= K) (small : P <= T/8)
  (bn : b <= 0) (rp : 0 <= r) (room : (m%:R+1)*(r-b) <= T/8).

(** Source for [aer_excess_top_level]: blueprint eq:ex:future.
    The whole-mass bound itself gives an admissible artificial
    competitor at the top. *)
Lemma aer_excess_top_level : cap b <= E (2*b-3*T/4).
Proof.
have pos := mulr_ge0 (ler0n R m) rp.
by rewrite real_exponential_order; move: rp room small bn; nra.
Qed.

(** Source for [aer_excess_dilation_room]: blueprint
    eq:ex:maximiser-bounds. A fixed or polynomial dilation
    is permitted if its logarithm is at most r. *)
Lemma aer_excess_dilation_room t :
    floor t <= cap t -> t+r < b.
Proof.
rewrite real_exponential_order=> low.
rewrite -(ltr_pM2l (ltac:(by have := ler0n R m; lra) : 0 < m%:R+1)).
case: (ltP t b)=> tb; last first.
- by have := ler_wpM2l (ler0n R m) tb;
    have := aer_excess_top_level; rewrite real_exponential_order; move: tp; nra.
by move: tp small room bn; nra.
Qed.

Variables A I : line -> line.
Hypotheses (env : aer_excess_envelope a b K (cap b) A I)
  (size : forall t, path t -> A t <= cap t).

(** Source for [aer_excess_envelope_cap]: blueprint eq:ex:future.
    The bound obtained from the full charge is preserved by
    the future envelope. *)
Theorem aer_excess_envelope_cap t : path t -> I t <= cap t.
Proof.
move=> it.
have high v p (tv : t <= v) (le : p <= cap v) :
    E (K*(t-v))* p <= cap t.
  apply: (le_trans (ler_wpM2l (ltW (real_exponential_positive laws _)) le)).
  rewrite -(real_exponential_add laws) real_exponential_order.
  have cmp := ler_wnM2r (ltac:(by lra) : t-v <= 0) k2.
  have work := ler_wpM2l (ler0n R m) tv; lra.
case: (aer_excess_attained env it)=> [->|[v [/andP[tv vb] ->]]].
- exact (high _ _ (andP it).2 (lexx _)).
exact (high _ _ tv (@size _ (introT andP (conj (le_trans (andP it).1 tv) vb)))).
Qed.
End ExcessRootScale.
