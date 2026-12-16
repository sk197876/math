(** OpenAI (2026), Proposition 4.3. The part of the background
    retained after localisation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  NearHitRates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NearHitRetention.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


(** Source for [aer_near_hit_retention]: blueprint
    eq:ct:nearhit-bank. The floor is present on every
    representative of the periodic cell. *)
Lemma aer_near_hit_retention (e d u w v : R) :
    0 <= e -> 0 <= d -> 0 <= u <= w -> v = w+d ->
    d <= v /\ 0 <= e/4*(u+d) <= e/4*v.
Proof.
move=> en dn /andP[un uw] ->.
have kn : 0 <= e/4 by rewrite divr_ge0 //.
split; first by rewrite lerDr (le_trans un uw).
apply/andP; split; first exact (mulr_ge0 kn (addr_ge0 un dn)).
by apply: (ler_wpM2l kn); rewrite lerD2r.
Qed.

(** Source for [aer_near_hit_threshold]: blueprint
    ct:separated, after eq:ct:nearhit-bank. Choose one
    threshold for the two comparisons. *)
Lemma aer_near_hit_threshold (T a b : R) :
  1 <= T -> 2 <= a -> 0 < b -> a+b <= L T -> a <= L T /\ b <= T.
Proof.
move=> one a2 bp high.
have tp := lt_le_trans ltr01 one.
have tangent := real_exponential_tangent laws (L T).
rewrite (real_exponential_logarithm laws tp) in tangent.
by split; lra.
Qed.
End NearHitRetention.
