(** Federer (1969), 5.4.11, p. 633. The finite Cauchy-product
    rectangles and triangles of the algebra exponential series. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import AlgebraUP Bilinear DividedBinomial EllipticSymbolOperator.
From Federer Require Import AlgebraExponentialCoefficients NormAlgebraExponentialSeries.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExponentialRectangles.
Variables (R : realType) (A : algebra R).
Local Notation mul := (alg_mul A).
Local Notation dp := (@divided_power R A).
Local Notation S := (@norm_algebra_exponential_partial R A).
Local Notation hb := (alg_bilinear A).

(** Source for [algebra_exponential_scaled_remainder]:
    5.4.11, p. 633. The addition identity in the opening paragraph. This
    supporting equality expresses the omitted terms of the finite product
    as the sum outside the triangle. *)
Theorem algebra_exponential_scaled_remainder (x : A) (s t : R) n :
  mul (S (s *: x) n.+1) (S (t *: x) n.+1) - S ((s+t) *: x) n.+1 =
    \sum_(j < n.+1) \sum_(k < n.+1)
      (if (n < k+j)%N then mul (dp (s *: x) k) (dp (t *: x) j) else 0).
Proof.
pose P k j := mul (dp (s *: x) k) (dp (t *: x) j).
have eRect : mul (S (s *: x) n.+1) (S (t *: x) n.+1) =
    \sum_(j < n.+1) \sum_(k < n.+1) P k j.
  rewrite /S (bilinear_sumr hb).
  apply: eq_bigr=> j _.
  by rewrite (bilinear_suml hb).
have eTri : S ((s+t) *: x) n.+1 =
    \sum_(j < n.+1) \sum_(k < n.+1) (if (k+j <= n)%N then P k j else 0).
  have eL : S ((s+t) *: x) n.+1 = \sum_(0<=i<n.+1) dp ((s+t) *: x) i.
    by rewrite /S big_mkord.
  rewrite eL algebra_exponential_scaled_triangle big_mkord.
  apply: eq_bigr=> j _.
  have hW : ((n-j).+1 <= n.+1)%N by change ((n-j)<=n)%N; rewrite leq_subr.
  rewrite big_mkord (big_ord_widen n.+1 (fun k => P k j) hW) big_mkcond.
  apply: eq_bigr=> k _.
  have hj : (j <= n)%N by move: (ltn_ord j); rewrite ltnS.
  have e : (k + j <= n)%N = (k <= n-j)%N.
    have eAdd : (k + j <= (n-j)+j)%N = (k <= n-j)%N by rewrite leq_add2r.
    by rewrite (subnK hj) in eAdd.
  by rewrite e ltnS.
rewrite eRect eTri -sumrB.
apply: eq_bigr=>j _.
rewrite -sumrB.
apply: eq_bigr=>k _.
by rewrite ltnNge; case: (k+j <= n)%N; rewrite ?subrr ?subr0.
Qed.
End ExponentialRectangles.
