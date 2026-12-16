(** OpenAI (2026), Theorem 1.1. Almost-everywhere regularity of stationary integral varifolds. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From OpenAI2026aer Require Import RegularityStatement TypicalRegularity TypicalFitting
  SignedCurved FitInduction FailureEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [aer_theorem_1_1]: OpenAI (2026), Theorem 1.1, p. 2,
    blueprint thm:main. At a typical point of the stratum of
    density Q apply the fitting construction of Lemma 7.1 and
    the estimate of Lemma 7.2. The curved estimate of Theorem 3.1
    applies both to the individual fits and to the centre surface.
    The argument of Section 8 gives regularity at this point. *)
Theorem aer_theorem_1_1 : OpenAI2026aer.RegularityStatement.aer_theorem_1_1_statement.
Proof.
apply: aer_typical_reduction=> R m l U V mp lp ou integral stationary.
apply: (@aer_typical_fitting R m l U V mp integral).
- move=> j k q high kp qp.
  have md : (0 < m <= m+l)%N by rewrite mp leq_addr.
  have order := leq_trans (isT : (2 <= 4)%N) high.
  pose J := ((2+(m+3))%N%:R:R).
  have jp : 0 < J by rewrite /J ltr0n.
  have pos := addr_gt0 (mulr_gt0 (ltr0n R 2) jp) (ltr0n R 4).
  have ep := divr_gt0 ltr01 (mulr_gt0 (ltr0n R 8) pos).
  exact (@aer_signed_curved_step R (m+l)%N m j k _ md order kp ep q qp).
move=> a Q T p q frame _ _ _ initial.
split.
- exists 4%N; split; first exact (leqnn _).
  exact (@aer_fit_induction R m l T p q a U V Q frame mp initial.1 ou
    integral.1 stationary initial 4%N).
exact (@aer_lemma_7_2_for_centre R m l T p q a U V Q frame mp lp initial.1 ou integral stationary).
Qed.
