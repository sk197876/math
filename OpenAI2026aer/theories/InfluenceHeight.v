(** OpenAI (2026), Proposition 8.4.
    A bound for the height on a ball in terms of the mass
    above the region of influence. *)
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

Section InfluenceHeight.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variables (m p : nat) (a r : R) (t z h : X -> R).
Local Notation f := (fun x => a*aer_psi p r (t x)*(z x)^+2*h x).
Local Notation disk := [set x | t x < r^+2].
Local Notation ae := (measure_almost_everywhere mu).
Local Notation int a0 := (is_measure_integral mu (real_total_integrand f) a0%:E).
Hypotheses (rp : 0 < r) (ap : 0 < a) (normal : a*r^+m = 1)
  (t0 : forall x, 0 <= t x) (hb : forall x, 0 <= h x <= 1).

Variable Y : set X.

(** Source for [aer_influence_height]: blueprint in:finish,
    eq:in:influencemass and eq:in:highermoment. Estimate the
    integral by the maximum of the squared height on the support
    times the mass above the region of influence. *)
Theorem aer_influence_height (e D H : R) :
  (2 <= p)%N -> 0 < D -> (mu (disk `&` Y) <= (e*r^+m)%:E)%E ->
  ae [set x | disk x -> (z x)^+2 <= D] ->
  (forall x, ~ Y x -> z x = 0) -> int H ->
  H <= 2 * p%:R*D*e.
Proof.
move=> p2 dp mass bound off hi.
pose b := 2 * p%:R:R.
have bp : 0 < b by rewrite /b mulr_gt0 ?ltr0n //; exact: leq_trans p2.
have cp := mulr_gt0 (mulr_gt0 ap bp) dp.
have outside x : r^+2 <= t x -> f x = 0.
  by move=> high; rewrite (aer_psi_outside p2 rp high) mulr0 !mul0r.
have small : ae [set x | f x <= a*b*D].
  apply: (measure_almost_everywhere_mono mm _ bound)=> x hx.
  change (f x <= a*b*D).
  case: (ltP (t x) (r^+2))=> [tx|high]; last by rewrite (outside _ high) ltW.
  have /andP[wp wb] := aer_psi_bounds p r (t0 x).
  have pos := mulr_ge0 (ltW ap) wp.
  apply: (le_trans (ler_piMr (mulr_ge0 pos (sqr_ge0 (z x))) (andP (hb x)).2)).
  exact (ler_pM pos (sqr_ge0 _) (ler_wpM2l (ltW ap) wb) (hx tx)).
have sub x : 0 < f x -> (disk `&` Y) x.
  move=> pos; split.
  - case: (ltP (t x) (r^+2))=> // high.
    by rewrite (outside x high) ltxx in pos.
  apply: contrapT=> out.
  by rewrite (off x out) expr0n mulr0 mul0r ltxx in pos.
have upper := aer_mass_upper_level mm cp hi small sub mass.
have same : a*b*D*(e*r^+m) = a*r^+m*(b*D*e) by ring.
by rewrite same normal mul1r in upper.
Qed.

End InfluenceHeight.
