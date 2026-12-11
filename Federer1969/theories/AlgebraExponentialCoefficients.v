(** Federer (1969), 5.4.11, p. 633. The binomial coefficient identity
    for two scalar multiples of the same endomorphism. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring.
From Federer Require Import AlgebraUP AlgebraPowers Bilinear DividedBinomial
  NaturalConvolutionAssociativity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExponentialCoefficients.
Variables (R : realType) (A : algebra R).
Local Notation mul := (alg_mul A).
Local Notation dp := (@divided_power R A).
Local Notation hb := (alg_bilinear A).

(** Source for [algebra_exponential_scaled_coefficient]:
    5.4.11, p. 633. The addition identity in the opening paragraph. This
    supporting lemma identifies each coefficient of the product for two
    scalar multiples of one operator. *)
Lemma algebra_exponential_scaled_coefficient (x : A) (s t : R) n :
  dp ((s+t) *: x) n =
    \sum_(j < n.+1) mul (dp (s *: x) (n-j)) (dp (t *: x) j).
Proof.
rewrite divided_power_scale exprDn scaler_suml.
apply: eq_bigr=>j _.
have hj : (j <= n)%N by move: (ltn_ord j); rewrite ltnS.
rewrite !divided_power_scale (bilZl hb) (bilZr hb) /divided_power.
rewrite (bilZl hb) (bilZr hb) -algebra_power_add (subnK hj) !scalerA.
have hc := @divided_binomial_coefficient R (@pchar_num R) n j hj.
rewrite -mulr_natr.
congr (_ *: _).
have eLeft : s^+(n-j) * t^+j * ('C(n,j)%:R:R) / (n`!)%:R =
    (s^+(n-j) * t^+j) * (((n`!)%:R:R)^-1 * 'C(n,j)%:R) by ring.
have eRight : s^+(n-j) * t^+j / ((n-j)`!)%:R / (j`!)%:R =
    (s^+(n-j) * t^+j) * (((n-j)`!)%:R^-1 / (j`!)%:R) by ring.
by rewrite eLeft eRight hc.
Qed.

(** Source for [algebra_exponential_scaled_triangle]:
    5.4.11, p. 633. The addition identity in the opening paragraph. This
    supporting equality arranges the finite coefficient sum as a triangle. *)
Lemma algebra_exponential_scaled_triangle (x : A) (s t : R) n :
  \sum_(0<=i<n.+1) dp ((s+t) *: x) i =
    \sum_(0<=j<n.+1) \sum_(0<=k<(n-j).+1)
      mul (dp (s *: x) k) (dp (t *: x) j).
Proof.
transitivity (\sum_(0<=i<n.+1) \sum_(0<=j<i.+1)
  mul (dp (s *: x) (i-j)) (dp (t *: x) j)).
- apply: eq_bigr=> i _.
  by rewrite algebra_exponential_scaled_coefficient big_mkord.
rewrite finite_triangular_sum_shift.
apply: eq_bigr=> j _.
by apply: eq_bigr=> k _; rewrite addnK.
Qed.
End ExponentialCoefficients.
