(** OpenAI (2026), Lemma 5.2. The envelope up to the first terminal level. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessFuture ExcessControl ExcessLevels
  ExcessSpeed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessTruncate.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables (a b K h : R) (A I : line -> line).
Local Notation factor := (fun t v => E (K*(t-v))).
Hypothesis env : aer_excess_envelope a b K h A I.

(** Source for [aer_excess_truncate]: blueprint eq:ex:future.
    The value of the envelope at the terminal level
    accounts for every competitor beyond it. *)
Theorem aer_excess_truncate e :
    a <= e <= b -> aer_excess_envelope a e K (I e) A I.
Proof.
move=> ie; have [ae eb] := andP ie.
have full t (it : a <= t <= e) : a <= t <= b :=
  introT andP (conj (andP it).1 (le_trans (andP it).2 eb)).
have end0 t (it : a <= t <= e) : factor t e * I e <= I t.
  have hi := aer_excess_envelope_growth env (full t it) ie (andP it).2.
  apply: (le_trans (ler_wpM2l (ltW (real_exponential_positive laws _)) hi)).
  rewrite mulrA -(real_exponential_add laws).
  have -> : K*(t-e)+K*(e-t) = 0 by ring.
  by rewrite (real_exponential_zero laws) mul1r.
constructor.
- exact end0.
- move=> t v it /andP[tv ve].
  exact (aer_excess_later env (full t it) (introT andP (conj tv (le_trans ve eb)))).
- move=> t it.
  have reached v z (eqn : I t = factor t v*z) (bd : factor e v*z <= I e) :
      I t = factor t e * I e.
    apply/eqP; rewrite eq_le (end0 t it) andbT.
    apply: (le_trans _ (ler_wpM2l (ltW (real_exponential_positive laws _)) bd)).
    rewrite mulrA -(real_exponential_add laws).
    have -> : K*(t-e)+K*(e-v) = K*(t-v) by ring.
    by rewrite eqn.
  case: (aer_excess_attained env (full t it))=> [eqn|[v [iv eqn]]].
  + left; exact (reached b h eqn (aer_excess_end env ie)).
  case: (leP v e)=> ve.
  + right; exists v; split=> //; exact (introT andP (conj (andP iv).1 ve)).
  have later := introT andP (conj (ltW ve) (andP iv).2).
  left; exact (reached v _ eqn (aer_excess_later env ie later)).
move=> t it; exact (aer_excess_continuous env (full t it)).
Qed.
End ExcessTruncate.
