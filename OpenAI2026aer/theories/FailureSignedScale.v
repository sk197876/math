(** OpenAI (2026), Lemma 7.2. The scale in the signed estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower
  RealPowerHalfNatural RealPowerNaturalHausdorff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureSignedScale.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).

Variables (j : nat) (C K ell b : R).
Local Notation kappa := (1/(4* j%:R)).
Local Notation d := (C* b^+2).
Local Notation T := (-L d).

(** Source for [aer_failure_signed_scale]: blueprint
    eq:ce:physicalparameters. Use the j-th power of the
    radius as a lower bound for b. This choice of kappa
    works for every ball in the sequence. *)
Lemma aer_failure_signed_scale :
  (0 < j)%N -> 1 <= C -> 0 < ell -> ell^+j <= b ->
  K^+2* ell <= 1 -> K* ell <= E (-(kappa* T)).
Proof.
move=> jp c1 ep eb small.
have jp0 : 0 < (j%:R:R) by rewrite ltr0n.
have kp : 0 < kappa := divr_gt0 ltr01 (mulr_gt0 (ltr0n R 4) jp0).
have lp := exprn_gt0 j ep.
have bp := lt_le_trans lp eb.
have dp := mulr_gt0 (lt_le_trans ltr01 c1) (exprn_gt0 2 bp).
have bound : (ell^+j)^+2 <= d :=
  le_trans (lerXn2r 2 (ltW lp) (ltW bp) eb) (ler_peMl (sqr_ge0 _) c1).
have pay : K* ell <= Num.sqrt ell.
  apply: (le_trans (ler_norm (K* ell))).
  rewrite -sqrtr_sqr.
  apply: ler_wsqrtr.
  by rewrite exprMn [ell^+2]expr2 mulrA; exact (ler_piMl (ltW ep) small).
apply: (le_trans pay).
rewrite mulrN opprK -(real_power_positive_base kappa dp).
apply: le_trans _ (real_power_monotone (sqr_ge0 _) bound kp).
rewrite -(@real_power_natural_exponent R (ell^+j) 2 (ltW lp))
  (real_power_positive_iterate (ltW lp) (ltr0n R 2) kp)
  -(real_power_natural_exponent j (ltW ep))
  (real_power_positive_iterate (ltW ep) jp0 (mulr_gt0 (ltr0n R 2) kp)).
have half : j%:R*(2* kappa) = (1/2:R) by field; rewrite (gt_eqF jp0).
by rewrite half real_power_positive_square_root.
Qed.

(** Source for [aer_failure_signed_level]: blueprint
    eq:ce:limitsign. The same threshold for the
    initial tolerance bounds the level from below
    on all the fitting balls. *)
Lemma aer_failure_signed_level (t : R) :
  1 <= C -> 0 < b -> d <= E (-t) -> t <= T /\ E (-T) = d.
Proof.
move=> c1 bp high.
have dp := mulr_gt0 (lt_le_trans ltr01 c1) (exprn_gt0 2 bp).
split; last by rewrite opprK (real_exponential_logarithm laws dp).
by rewrite lerNr -real_exponential_order (real_exponential_logarithm laws dp).
Qed.
End FailureSignedScale.
