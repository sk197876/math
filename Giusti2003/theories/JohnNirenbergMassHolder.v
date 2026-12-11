(** Giusti (2003), Lemma 2.3, p. 60.
    The second Holder inequality in the proof bounds the sum of the
    integrated child oscillations by their partition budget and mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import NonnegativeSum RealPower RealPowerSuccessor.
From Giusti2003 Require Import JohnNirenbergHolder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MassHolder.
Variables (R : realType) (I : choiceType).
Variable D : set I.
Variables mass osc : I -> R.
Hypotheses (hM : forall i, D i -> 0 < mass i) (hA : forall i, D i -> 0 <= osc i).
Local Notation Sum h := (nonnegative_sum D (fun i => (h i)%:E)).

Definition giusti_jn_cell_power (p : R) (i : I) := mass i * real_power (osc i/mass i) p.

Theorem giusti_2_3_oscillation_mass_holder (p q S M : R) :
  0 < p -> 0 < q -> p^-1+q^-1 = 1 -> 0 < S -> 0 < M ->
  (Sum (giusti_jn_cell_power p) <= S%:E)%E -> (Sum mass <= M%:E)%E ->
  (Sum osc <= (real_power S p^-1 * real_power M q^-1)%:E)%E.
Proof.
move=> hp hq he hS hM' hBudget hMass.
have hPi : 0 < p^-1 by rewrite invr_gt0.
have hQi : 0 < q^-1 by rewrite invr_gt0.
have hM0 i : D i -> 0 <= mass i by move=> hi; exact: ltW (hM hi).
have hCell i : D i -> 0 <= giusti_jn_cell_power p i.
  move=> hi; exact: (mulr_ge0 (hM0 i hi) (real_power_nonnegative _ _)).
have hE i : D i -> osc i =
    real_power (giusti_jn_cell_power p i) p^-1 * real_power (mass i) q^-1.
  move=> hi.
  have hA' := divr_ge0 (hA hi) (hM0 i hi).
  have hEl := @real_power_product R (mass i) (real_power (osc i/mass i) p)
    p^-1 (hM0 i hi) (real_power_nonnegative _ _).
  rewrite /giusti_jn_cell_power hEl real_power_root_cancel // mulrAC.
  rewrite -(@real_power_add_exponents_positive R (mass i) p^-1 q^-1 (hM hi)) he (@real_power_one_exponent R (mass i) (hM0 i hi)).
  by rewrite mulrC divfK ?(lt0r_neq0 (hM hi)).
have hLe : (Sum osc <=
    Sum (fun i => real_power (giusti_jn_cell_power p i) p^-1 * real_power (mass i) q^-1))%E.
  apply: nonnegative_sum_mono=> i hi.
  by rewrite (@hE i hi).
apply: le_trans hLe _.
exact: (@giusti_2_3_weighted_sum_holder R I D (giusti_jn_cell_power p) mass
  hCell hM0 p^-1 q^-1 S M hPi hQi he hS hM' hBudget hMass).
Qed.
End MassHolder.

Section OscillationHolder.
Variables (R : realType) (I : choiceType).
Variable D : set I.
Variables v a : I -> R.
Hypotheses (hv : forall i, D i -> 0 <= v i) (ha : forall i, D i -> 0 <= a i).
Local Notation Sum h := (nonnegative_sum D (fun i => (h i)%:E)).

Theorem giusti_2_3_child_oscillation_holder (p beta S T : R) :
  0 < p -> 0 < beta -> beta <= 1 -> 0 < S -> 0 < T ->
  (Sum (fun i => real_power (v i) p) <= S%:E)%E -> (Sum a <= T%:E)%E ->
  (Sum (fun i => real_power (v i) (p*(1-beta)) * real_power (a i) beta) <=
    (real_power S (1-beta) * real_power T beta)%:E)%E.
Proof.
move=> hp hb hb1 hS hT hV hA.
have [->|hbN] := eqVneq beta 1.
- rewrite subrr (real_power_zero_exponent S) mul1r
    (@real_power_one_exponent R T (ltW hT)).
  apply: (le_trans _ hA).
  apply: nonnegative_sum_mono=> i hi.
  by rewrite mulr0 real_power_zero_exponent mul1r (@real_power_one_exponent R (a i) (ha hi)).
have hAlpha : 0 < 1-beta by rewrite subr_gt0 lt_neqAle hbN hb1.
have hPow i : D i -> 0 <= real_power (v i) p by move=> _; exact: real_power_nonnegative.
have hBound := @giusti_2_3_weighted_sum_holder R I D (fun i => real_power (v i) p) a
  hPow ha (1-beta) beta S T hAlpha hb (subrK beta 1) hS hT hV hA.
apply: le_trans _ hBound.
apply: nonnegative_sum_mono=> i hi.
by rewrite (@real_power_positive_iterate R (v i) p (1-beta) (hv hi) hp hAlpha).
Qed.
End OscillationHolder.
