(** OpenAI (2026), Lemma 7.2. Application of the signed estimate at the fitted scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import FailureSignedScale SignedExcessRates FitPairAnchor.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureSignedSize.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation rate := (@aer_signed_rate R).
Variables (m Q j : nat) (A t0 e : R).
Local Notation kappa := (1/(4* j%:R)).
Local Notation price := ((32:R)^+m* A).

(** Source for [aer_failure_signed_size]: blueprint ce:failed,
    eq:ce:limitsign. The signed estimate on the disk
    of radius one thirty-second of the fitting length
    is uniform in the centre and in the fitting scale. *)
Definition aer_failure_signed_size u :=
  forall ell b, 0 < ell <= u -> 0 < b <= u -> ell^+j <= b ->
    exists t, [ /\ t0 <= t, 21* ell <= E (-(kappa* t)),
      A* b^+2* ell^+m = E (-t)*(ell/32)^+m &
      E (-rate Q t)* E (-t)*(ell/32)^+m <= e* b^+2* ell^+m ].

(** Source for [aer_failure_signed_size_make]: blueprint
    eq:ce:limitsign. First fix the error. Then use the
    divergence of the rate in Theorem 3.1. *)
Theorem aer_failure_signed_size_make :
    (0 < j)%N -> 1 <= A -> 0 < e ->
    exists u, 0 < u /\ aer_failure_signed_size u.
Proof.
move=> jp a1 ep.
have [v [vp pay]] := @aer_fit_small_factor R A e ep.
have [t1 [_ rate0]] := @aer_signed_rate_unbounded R Q (-L v).
have t32 : (1:R) <= 32 by rewrite ler1n.
have p1 : 1 <= price := le_trans a1 (ler_peMl (le_trans ler01 a1) (exprn_ege1 m t32)).
have [u1 [a low]] := @aer_fit_small_factor R price (E (-Num.max t0 t1))
  (real_exponential_positive laws _).
have [u2 [b2 tiny]] := @aer_fit_small_factor R (21^+2) 1 ltr01.
exists (Num.min 1 (Num.min u1 u2)); split; first by rewrite !lt_min ltr01 a b2.
move=> ell b /andP[lp le] /andP[bp be] lb.
rewrite !le_min in le be.
move/andP: be=> [b1 /andP[bu _]].
have bound := ler_piMl (ltW bp) b1.
have small : price* b^+2 <= E (-Num.max t0 t1).
  by apply: low; rewrite sqr_ge0 expr2 (le_trans bound bu).
have [base val0] := @aer_failure_signed_level R price b (Num.max t0 t1) p1 bp small.
rewrite ge_max in base; move/andP: base=> [large enough].
pose t := -L (price* b^+2).
have fee : A* E (-rate Q t) <= e.
  apply: pay; rewrite (ltW (real_exponential_positive laws _)) /=.
  by rewrite -(real_exponential_logarithm laws vp) real_exponential_order lerNl;
    exact (rate0 t enough).
have eqn : A* b^+2* ell^+m = E (-t)*(ell/32)^+m.
  have pay0 : (32:R)^+m*(ell/32)^+m = ell^+m.
    by rewrite -exprMn mulrC divfK ?gt_eqF // ltr0n.
  by rewrite val0 -pay0; ring.
exists t; split=> //.
- apply: (@aer_failure_signed_scale R j price 21 ell b jp p1 lp lb).
  by apply: tiny; rewrite (ltW lp) (andP (andP le).2).2.
rewrite -mulrA -eqn !mulrA [E _ * A]mulrC.
exact (ler_wpM2r (exprn_ge0 m (ltW lp)) (ler_wpM2r (ltW bp) (ler_wpM2r (ltW bp) fee))).
Qed.
(** Source for [aer_failure_signed_lengths]: blueprint
    eq:ce:physicalparameters. The fourfold enlargement
    is the disk used in the estimate of the charge. *)
Lemma aer_failure_signed_lengths (x h : R) :
    0 < x -> h <= 1 ->
    [ /\ x/32 <= x/2, 20*x+h*x <= 21*x & x/8 = 4*(x/32) ].
Proof.
move=> xp hh.
have := ler_piMl (ltW xp) hh.
by split; lra.
Qed.

End FailureSignedSize.
