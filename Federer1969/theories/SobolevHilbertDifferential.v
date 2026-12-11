(** Federer (1969), 5.2.4, pp. 537–538, the length used for each
    derivative under the square integral. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom InnerProductUP InnerNorm
  LinearBasis OrthonormalFamilies SymmetricForms SymmetricFormInner
  SymmetricFormWordSquares.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section HilbertDifferential.
Variable R : realType.
Variables X Y Z : lmodType R.
Variables (B : X -> X -> R) (C : Y -> Y -> R).
Hypotheses (hB : is_inner_product B) (hC : is_inner_product C).
Variables (m i : nat) (e : 'I_m -> X).
Hypotheses (he : is_basis e) (hOrth : orthonormal_family B e).
Variable ev : {ffun 'I_i -> X} -> Hom Z Y.

(** Source for [sobolev_hilbert_differential_length]: supporting
    expression for the differential length in Federer 5.2.4,
    pp. 537–538. The existing norm calculation of 1.10.6 defines
    the same number through the orthonormal word evaluations. *)
Definition sobolev_hilbert_differential_length (z : Z) : R :=
  Num.sqrt ((i`!)%:R^-1 *
    \sum_(s : {ffun 'I_i -> 'I_m})
      (inner_norm hC (ev [ffun j => e (s j)] z))^+2).

(** Source for [sobolev_hilbert_differential_lengthE]: the
    normalized symmetric length of the derivative under the integral
    in Federer 5.2.4 is exactly the one from 1.10.6, p. 49.
    Every representative agreeing on all tuples has that length. *)
Lemma sobolev_hilbert_differential_lengthE (z : Z) (phi : S_m X Y i) :
  (forall t, phi t = ev [ffun j => tnth t j] z) ->
  sobolev_hilbert_differential_length z = symmetric_form_norm hB hC he i phi.
Proof.
move=> hPhi.
have hSum :
    (\sum_(s : {ffun 'I_i -> 'I_m})
      (inner_norm hC (ev [ffun j => e (s j)] z))^+2) =
    \sum_(s : {ffun 'I_i -> 'I_m}) (inner_norm hC (phi [tuple e (s j) | j<i]))^+2.
  apply: eq_bigr=> s _.
  rewrite hPhi.
  have -> : [ffun j => tnth [tuple e (s k) | k<i] j] = [ffun j => e (s j)].
    by apply/ffunP=> j; rewrite !ffunE tnth_mktuple.
  by [].
have hFact : ((i`!)%:R : R) != 0 by rewrite pnatr_eq0 -lt0n fact_gt0.
rewrite /sobolev_hilbert_differential_length hSum
  -(symmetric_form_norm_word_squares hB hC he hOrth phi)
  mulrA (mulVf hFact) mul1r sqrtr_sqr.
apply: ger0_norm.
exact: inner_norm_nonnegative.
Qed.
End HilbertDifferential.
