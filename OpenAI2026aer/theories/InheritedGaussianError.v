(** OpenAI (2026), Lemma 2.9. Curved charts inherited
    from a ball of larger radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From OpenAI2026aer Require Import ScaledVariation GaussianGeometricError GaussianBalance.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InheritedGaussianError.
Variables (R : realType) (m n : nat) (k : R).
Local Notation c := (@aer_variation_constant R m k).
Local Notation geom t d l := (@aer_gaussian_geometric_factor R m k t d l).


Variables (d l t : R) (curved : bool).
Local Notation alpha r := ((if curved then geom t d r else 0)+6*d).
Local Notation beta := (n%:R*(6*d)).

(** Source for [aer_inherited_gaussian_error]: blueprint
    eq:st:gamma and eq:lt:gaussian-curved. The metric
    error is controlled by the original scale p,
    also on a ball of radius l less than p. *)
Lemma aer_inherited_gaussian_error (p B : R) :
  0 <= k -> 0 <= l -> l <= p -> 0 <= t -> 0 <= d -> 0 <= B -> d <= B * p ->
  beta+alpha l <= aer_gaussian_error_constant m n k B * (p+t).
Proof.
move=> kn ln lp tn dn bn db.
have cn : 0 <= c by rewrite /aer_variation_constant le_max (mulr_ge0 (ler0n R 4) kn).
have hi := aer_gaussian_combined_factor m n curved kn (le_trans ln lp) tn dn bn db.
apply: (le_trans _ hi); rewrite lerD2l lerD2r.
case: curved=> //; rewrite /aer_gaussian_geometric_factor lerD2l.
exact (ler_wpM2l (mulr_ge0 (ler0n R 2) cn) lp).
Qed.
End InheritedGaussianError.
