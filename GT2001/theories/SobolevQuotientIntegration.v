(** Gilbarg and Trudinger (2001), Lemma 7.24, p. 169.
    Translate the signed pairing to move a forward difference quotient
    from the field to a backward difference quotient of the test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  LpConjugatePair MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  RealTranslationIntegral SummableRealFunctionUP SummableRealArithmetic
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarPairingValue TotalLpPairingBound.
From GT2001 Require Import MollificationLpTranslation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section QuotientIntegration.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation L p := (total_scalar_lp Leb p%:E).
Local Notation Pair f g := (total_scalar_pairing Leb f g).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Definition gt_7_24_difference_quotient (d : T) (h : R) (u : T -> R) x :=
  h^-1*(u (x+h*:d)-u x).
Local Notation delta := gt_7_24_difference_quotient.

Lemma gt_7_24_difference_quotient_in_lp (p : R) (d : T) (h : R) (u : T -> R) :
  L p u -> L p (delta d h u).
Proof.
move=> hu.
have hv := (@gt_7_25_scalar_lp_translation R n p u (h*:d) hu).1.
have hSum := @total_scalar_lp_subtract R T Leb hm p%:E _ _ hv hu.
have hSc := @total_scalar_lp_scale R T Leb hm p%:E h^-1 _ hSum.
have e : (fun x : T => h^-1*(u (h*:d+x)-u x)) = delta d h u.
  by apply: funext=> x; rewrite /delta [h*:d+x]addrC.
by rewrite e in hSc.
Qed.

Theorem gt_7_24_difference_quotient_pairing (p q : R) (d : T) (h : R) (u f : T -> R) :
  is_lp_conjugate_pair q%:E p%:E -> L p u -> L q f ->
  Pair f (delta d h u) = - Pair (delta d (-h) f) u.
Proof.
move=> hC hu hf.
pose F x := f (x+(-h)*:d).
have hF : L q F.
  have he : F = (fun x : T => f ((-h)*:d+x)) by apply: funext=> x; rewrite /F addrC.
  rewrite he; exact: (@gt_7_25_scalar_lp_translation R n q f ((-h)*:d) hf).1.
have hI := (@total_lp_pairing_specification_and_bound R T Leb hm q%:E p%:E f u hC hf hu).1.
have hJ := (@total_lp_pairing_specification_and_bound R T Leb hm q%:E p%:E F u hC hF hu).1.
have hT := @real_translation_integral R T Leb hm (h*:d) (fun x => F x*u x) _
  (@euclidean_distribution_measure_translation R n (h*:d)) hJ.
have eT : (fun x : T => F (x+h*:d)*u (x+h*:d)) = (fun x : T => f x*u (x+h*:d)).
  by apply: funext=> x; rewrite /F scaleNr addrK.
rewrite eT in hT.
have hA := @real_total_integral_scale R T Leb hm _ _ h^-1
  (@real_total_integral_subtract R T Leb hm _ _ _ _ hT hI).
have eA : (fun x : T => h^-1*(f x*u (x+h*:d)-f x*u x)) =
    (fun x : T => f x*delta d h u x).
  by apply: funext=> x; rewrite /delta; ring.
rewrite eA in hA.
have hB := @real_total_integral_scale R T Leb hm _ _ ((-h)^-1)
  (@real_total_integral_subtract R T Leb hm _ _ _ _ hJ hI).
have eB : (fun x : T => (-h)^-1*(F x*u x-f x*u x)) =
    (fun x : T => delta d (-h) f x*u x).
  by apply: funext=> x; rewrite /delta /F; ring.
rewrite eB in hB.
have hAprime := (@total_lp_pairing_specification_and_bound R T Leb hm q%:E p%:E f (delta d h u)
  hC hf (@gt_7_24_difference_quotient_in_lp p d h u hu)).1.
have hBprime := (@total_lp_pairing_specification_and_bound R T Leb hm q%:E p%:E (delta d (-h) f) u
  hC (@gt_7_24_difference_quotient_in_lp q d (-h) f hf) hu).1.
rewrite (EFin_inj (measure_integral_unique hAprime hA)) (EFin_inj (measure_integral_unique hBprime hB)).
by rewrite invrN mulNr opprK.
Qed.
End QuotientIntegration.
