(** OpenAI (2026), Proposition 7.4, blueprint ce:weights.
    Contribution of the separated mass to the corrected height. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP.
From OpenAI2026aer Require Import RadialWeights MassLevels.
From Federer Require Import RealPower RealPowerNaturalHausdorff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparatedHeight.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variables (m p : nat) (a r : R) (t z h : X -> R).
Local Notation f := (fun x => a*aer_psi p r (t x)*(z x)^+2*h x).
Local Notation disk := [set x | t x < r^+2].
Local Notation ae := (measure_almost_everywhere mu).
Local Notation int a0 := (is_measure_integral mu (real_total_integrand f) a0%:E).
Hypotheses (rp : 0 < r) (ap : 0 < a) (normal : a*r^+m = 1)
  (t0 : forall x, 0 <= t x) (hb : forall x, 0 <= h x <= 1).
Variables (d ell b c K : R).
Local Notation q := (m+p.-1)%N.
Local Notation u := (ell/r).
Local Notation cost := (c*K*b^+2/4).

(** Source for [aer_separated_height]: blueprint ce:weights,
    eq:ce:payingweights and eq:ce:payingheight. On Y the separation
    is at least b times the supremum of the displacement. *)
Theorem aer_separated_height (Y : set X) (H : R) :
  0 < d -> 0 < ell -> 0 < b -> 0 < K -> int H ->
  ((c*ell^+m)%:E <= mu Y)%E ->
  (forall x, Y x -> [/\ b*d*r <= z x, 1/2 <= h x &
    K*u^+p.-1 <= aer_psi p r (t x)]) ->
  cost*d^+2*u^+q <= H/r^+2.
Proof.
move=> dp ep bp kp hi mass good.
have up := divr_gt0 ep rp.
pose A := a*(K*u^+p.-1)*(b*d*r)^+2.
have wp := mulr_gt0 kp (exprn_gt0 p.-1 up).
have zp := mulr_gt0 (mulr_gt0 bp dp) rp.
have pos : 0 < A := mulr_gt0 (mulr_gt0 ap wp) (exprn_gt0 2 zp).
have cp : 0 < A/4 by rewrite divr_gt0.
have nn x : 0 <= f x.
  have w0 := (andP (aer_psi_bounds p r (t0 x))).1.
  exact (mulr_ge0 (mulr_ge0 (mulr_ge0 (ltW ap) w0) (sqr_ge0 _)) (andP (hb x)).1).
have high x : Y x -> A/4 < f x.
  move=> yx; have [zd hh ww] := good x yx.
  have h2 : A/4 < A*(1/2) by rewrite mulrA mulr1; lra.
  apply: (lt_le_trans h2).
  apply: (ler_pM (ltW pos) _ _ hh); first by rewrite divr_ge0.
  exact (ler_pM (ltW (mulr_gt0 ap wp)) (sqr_ge0 _) (ler_wpM2l (ltW ap) ww)
    (lerXn2r 2 (ltW zp) (le_trans (ltW zp) zd) zd)).
have low := aer_mass_lower_level mm cp hi nn high mass.
rewrite ler_pdivlMr ?exprn_gt0 //.
apply: (le_trans _ low).
have ratio : ell^+m = u^+m*r^+m by rewrite -exprMn divfK ?(gt_eqF rp).
rewrite ratio exprD.
have same : A/4*(c*(u^+m*r^+m)) =
    a*r^+m*(cost*d^+2*(u^+m*u^+p.-1)*r^+2) by rewrite /A; ring.
by rewrite same normal mul1r.
Qed.

(** Source for [aer_separated_power]: blueprint ce:weights,
    eq:ce:height. The integer exponent 2 + m + (p - 1) suffices.
    Use the weaker comparison d <= B times the relative radius. *)
Lemma aer_separated_power (B H : R) :
  0 < d -> 0 < ell -> 0 < b -> 0 < c -> 0 < K -> 0 < B ->
  d <= B*u -> cost*d^+2*u^+q <= H/r^+2 ->
  real_power d ((2+q)%N%:R) <= (B^+q/cost)*(H/r^+2).
Proof.
move=> dp ep bp cp kp Bp bound low.
have pos : 0 < cost by rewrite divr_gt0 // mulr_gt0 ?mulr_gt0 ?exprn_gt0.
have step := lerXn2r q (ltW dp) (le_trans (ltW dp) bound) bound.
rewrite (real_power_natural_exponent _ (ltW dp)) exprD.
apply: (le_trans (ler_wpM2l (sqr_ge0 _) step)).
have pc : 0 < B^+q/cost by rewrite divr_gt0 ?exprn_gt0.
apply: (le_trans _ (ler_wpM2l (ltW pc) low)).
by rewrite exprMn -[cost*d^+2*_]mulrA [B^+q/cost*_]mulrA divfK ?(gt_eqF pos) // mulrCA.
Qed.

End SeparatedHeight.
