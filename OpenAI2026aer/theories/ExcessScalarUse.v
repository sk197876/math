(** OpenAI (2026), Lemma 5.2. Consequences of the weighted scalar estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessFuture ExcessControl ExcessLevels
  ExcessSpeed ExcessRootScale ExcessGrowthRate ExcessGrowthPay ExcessRun ExcessCellCost
  ExcessSmallCost.
From Federer Require Import FlatExponentialPowerBound RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessScalarUse.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Variables (T F C : R) (G D Y : R -> R).
Local Notation grow := (fun (U : R -> R) t => E t^+2*U (E t)).
Local Notation W := (grow G).
Local Notation d := (E (-T)).
Hypotheses (t1 : 1 <= T) (fp : 4 <= F) (logT : L T <= F/2).
Variables a b : R.
Hypothesis scalar : forall s, E a <= s -> 2*T*s <= E b ->
  G s <= C*(D s+Y s)+d/2.

(** Source for [aer_excess_scalar_use]: blueprint eq:ex:maximiser-bounds.
    At a maximiser above the benchmark the error costs
    at most half the charge itself. *)
Lemma aer_excess_scalar_use t :
    a <= t <= b -> t+F < b -> E (2*t-T/2) <= W t ->
    W t <= (2*C)*(grow D t+grow Y t).
Proof.
move=> /andP[at0 _] room large.
have sp := real_exponential_positive laws t.
have tp := lt_le_trans ltr01 t1.
have low : d <= G (E t).
  rewrite -(ler_pM2l (exprn_gt0 2 sp)).
  apply: (le_trans _ large).
  by rewrite expr2 -!(real_exponential_add laws) real_exponential_order; lra.
have step := @scalar _ (ltac:(by rewrite real_exponential_order; exact at0) :
    E a <= E t) (@aer_excess_cell_room R T F t b t1 fp logT room).
have le := @aer_excess_scalar_gain R T C (G (E t)) _ (d/2)
  (le_trans (ltW (real_exponential_positive laws _)) low) low step (lexx _).
by rewrite -mulrDr mulrCA; exact (ler_wpM2l (sqr_ge0 _) le).
Qed.

(** Source for [aer_excess_scalar_power]: blueprint eq:ex:derivatives.
    On a run the same error fits every fixed inverse
    power of the logarithmic level. *)
Theorem aer_excess_scalar_power (P : nat) t I A u :
    F^+4 <= T -> P%:R <= F -> a <= t -> t+F < b ->
    0 < u <= T/2 -> I = E (2*t-u) -> A <= W t ->
    A <= C*(grow D t+grow Y t)+(u^+P)^-1*I.
Proof.
move=> high small at0 room cap eqn aw.
have step := @scalar _ (ltac:(by rewrite real_exponential_order; exact at0) :
    E a <= E t) (@aer_excess_cell_room R T F t b t1 fp logT room).
have bound : G (E t) <= C*(D (E t)+Y (E t))+d.
  by apply: (le_trans step); rewrite lerD2l; have := real_exponential_positive laws (-T);
    lra.
have low : L T <= F by move: fp logT; lra.
rewrite -mulrDr; apply: (le_trans aw).
exact (@aer_excess_scalar_level R T F P C _ _ t u I t1 fp low high small cap eqn bound).
Qed.

Variables (K r L0 a0 e : R) (A I : line -> line).
Hypothesis run : @aer_excess_run R a b T a0 K r L0 A W e I.
Local Notation level := (fun t => 2*t-L (I t)).

(** Source for [aer_excess_dilation]: blueprint eq:ex:dilations.
    This includes every fixed enlargement used in
    the flux estimate of Lemma 6.2. *)
Theorem aer_excess_dilation t u :
    a <= t <= e -> 1 <= u -> u*E t <= E b ->
    G (u*E t) <= L0* pow u (K-2)*E (-level t).
Proof.
move=> it up room.
have pos := lt_le_trans ltr01 up.
have ln : 0 <= L u by rewrite -real_logarithm_one real_logarithm_order ?ltr01.
have le : t <= L u+t <= b.
  apply/andP; split; first by rewrite lerDr.
  by rewrite -real_exponential_order (real_exponential_add laws)
    (real_exponential_logarithm laws pos).
have hi := aer_excess_run_future run it le.
have ip := aer_excess_envelope_positive (aer_excess_run_envelope run)
  (aer_excess_run_value run) it.
have eqn : I t = E (2*t-level t).
  by rewrite subKr (real_exponential_logarithm laws ip).
have same : E (L u+t) = u*E t.
  by rewrite (real_exponential_add laws) (real_exponential_logarithm laws pos).
rewrite -(ler_pM2l (exprn_gt0 2 (real_exponential_positive laws (L u+t))))
  -same.
apply: (le_trans hi).
rewrite [in leLHS]eqn (real_power_positive_base _ pos) expr2.
have id : E (L u+t)*E (L u+t)*(L0*E ((K-2)*L u)*E (-level t)) =
    E (L u+t)*E (L u+t)*E ((K-2)*L u)*E (-level t)*L0 by ring.
rewrite id [L0*E _]mulrC [E _*(E _*L0)]mulrA -!(real_exponential_add laws).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; congr (_*L0); congr (E _); ring.
Qed.
End ExcessScalarUse.
