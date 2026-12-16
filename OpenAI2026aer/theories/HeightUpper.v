(** OpenAI (2026), Proposition 7.4, blueprint ce:weights.
    Upper bound for the corrected height. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP.
From OpenAI2026aer Require Import RadialWeights MassLevels.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightUpper.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variables (m p : nat) (a r : R) (t z h : X -> R).
Local Notation f := (fun x => a*aer_psi p r (t x)*(z x)^+2*h x).
Local Notation disk := [set x | t x < r^+2].
Local Notation ae := (measure_almost_everywhere mu).
Local Notation int a0 := (is_measure_integral mu (real_total_integrand f) a0%:E).
Hypotheses (rp : 0 < r) (ap : 0 < a) (normal : a*r^+m = 1)
  (t0 : forall x, 0 <= t x) (hb : forall x, 0 <= h x <= 1).

(** Source for [aer_height_upper]: blueprint ce:weights, eq:ce:height.
    The projection factor is at most one. Bound the other two factors
    on the support and use the normalised mass of the ball. *)
Theorem aer_height_upper (d M H : R) :
  (2 <= p)%N -> 0 < d -> (mu disk <= (M*r^+m)%:E)%E ->
  ae [set x | disk x -> 0 <= z x <= d*r] -> int H ->
  H/r^+2 <= 2 * p%:R*M*d^+2.
Proof.
move=> p2 dp mass bound hi.
pose b := 2 * p%:R:R.
have bp : 0 < b by rewrite /b mulr_gt0 ?ltr0n //; exact: leq_trans p2.
have cp : 0 < a*b*(d*r)^+2 := mulr_gt0 (mulr_gt0 ap bp) (exprn_gt0 2 (mulr_gt0 dp rp)).
have outside x : r^+2 <= t x -> f x = 0.
  by move=> high; rewrite (aer_psi_outside p2 rp high) mulr0 !mul0r.
have small : ae [set x | f x <= a*b*(d*r)^+2].
  apply: (measure_almost_everywhere_mono mm _ bound)=> x hx.
  change (f x <= a*b*(d*r)^+2).
  case: (ltP (t x) (r^+2))=> [tx|high]; last by rewrite (outside _ high) ltW.
  have /andP[zp zd] := hx tx.
  have /andP[wp wb] := aer_psi_bounds p r (t0 x).
  have pos := mulr_ge0 (ltW ap) wp.
  apply: (le_trans (ler_piMr (mulr_ge0 pos (sqr_ge0 (z x))) (andP (hb x)).2)).
  exact (ler_pM pos (sqr_ge0 _) (ler_wpM2l (ltW ap) wb)
    (lerXn2r 2 zp (le_trans zp zd) zd)).
have sub x : 0 < f x -> disk x.
  move=> pos; case: (ltP (t x) (r^+2))=> // high.
  by rewrite (outside x high) ltxx in pos.
have upper := aer_mass_upper_level mm cp hi small sub mass.
rewrite ler_pdivrMr ?exprn_gt0 //.
apply: (le_trans upper).
have same : a*b*(d*r)^+2*(M*r^+m) = a*r^+m*(b*M*d^+2*r^+2) by ring.
by rewrite same normal mul1r.
Qed.

End HeightUpper.
