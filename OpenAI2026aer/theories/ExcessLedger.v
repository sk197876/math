(** OpenAI (2026), Lemma 5.2. The two balances on one interval. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ContactDerivative ExcessComparison ExcessPayment
  ExcessBank ExcessLogIntegral.
From Federer Require Import ScalarAbsoluteValueCurve.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessLedger.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables (s rho j C : R) (M P Q S J Z : R -> R) (radial : R -> R -> Prop).
Local Notation grow := (fun (U : R -> R) t => E t^+2*U (E t)).
Local Notation A := (grow M).
Local Notation f := (fun t => E t^+2*(S (E t)-J (E t))).
Local Notation path := (fun t => L s <= t <= L rho).
Hypotheses (sp : 0 < s) (sr : s <= rho) (c1 : 1 <= C)
  (start : Z (L s) = 0) (first : 0 <= f (L s))
  (bank : forall t, path t -> diff Z t (f t) /\ 0 <= Z t)
  (terms : forall v, s <= v <= rho ->
    [ /\ 0 <= P v, 0 <= Q v, 0 <= J v & S v = 2*M v-P v-C*Q v ])
  (horizontal : forall v, s <= v <= rho ->
    exists z err, [ /\ radial v z, 0 <= j*z, `|err| <= v^+2*J v &
      diff (fun u => u^+2*M u) v
        ((v^+2*(2*M v-P v)+v^+2*(j*z)+err)/v) ]).

Local Lemma excess_ledger_scale t : path t -> s <= E t <= rho.
Proof.
have rp := lt_le_trans sp sr.
by rewrite -[s in s <= E t](real_exponential_logarithm laws sp)
  -[rho in E t <= rho](real_exponential_logarithm laws rp)
  !real_exponential_order.
Qed.

Local Lemma excess_ledger_pair t :
    exists p : R * R, path t ->
    [ /\ radial (E t) p.1, 0 <= j* p.1, diff A t p.2 &
      `|p.2-(2*A t-grow P t+E t^+2*(j* p.1))| <= grow J t ].
Proof.
case: (boolP (path t))=> it; last by exists (0,0); rewrite (negPf it).
have [z [err [int pos bound der]]] := @horizontal _ (excess_ledger_scale it).
exists (z,E t^+2*(2*M (E t)-P (E t))+E t^+2*(j*z)+err).
move=> _; split=> //=.
- exact (@aer_excess_log_derivative R (fun u => u^+2*M u) t _ der).
by rewrite [E t^+2*_+_+_-_](_ : _ = err) //; ring.
Qed.

(** Source for [aer_excess_ledger]: blueprint eq:ex:bank.
    Choose a radial integral at each scale. The signed
    cumulative integral already starts at the contact
    scale, even when the hit is at a larger scale. *)
Theorem aer_excess_ledger :
    exists r dA : R -> R,
      (forall t, path t -> radial (E t) (r t)) /\
      @aer_excess_balance R (L s) (L rho) C A Z dA f (grow P) (grow Q)
        (fun t => E t^+2*(j*r t)) (grow J).
Proof.
have [p spec] := choice excess_ledger_pair.
exists (fun t => (p t).1),(fun t => (p t).2); split.
- by move=> t it; have [ok _ _ _] := spec t it.
constructor=> //.
- by move=> t it; have [_ _ der _] := spec t it.
- by move=> t it; exact (@bank _ it).1.
- move=> t it.
  have [pn qn jn _] := @terms _ (excess_ledger_scale it).
  have [_ pos _ _] := spec t it.
  by split; [exact (@bank _ it).2| | | |]; apply: mulr_ge0; rewrite ?sqr_ge0.
- move=> t it; have [_ _ _ eqn] := @terms _ (excess_ledger_scale it).
  by rewrite eqn; ring.
by move=> t it; have [_ _ _ le] := spec t it.
Qed.
End ExcessLedger.
