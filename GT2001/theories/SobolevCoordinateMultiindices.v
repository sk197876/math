(** Gilbarg and Trudinger (2001), (7.16) and (7.22), pp. 149 and 153.
    At orders one and two the multiindices in the Sobolev norm are
    represented by, respectively, one coordinate and a pair of coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra.
From Federer Require Import SymmetricMultiIndices SymmetricIndexBounds
  SymmetricExponentWords SymmetricMonomials.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevSecondDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section CoordinateMultiindices.
Variable n : nat.
Local Notation word a := (symmetric_monomial_word idfun (symmetric_indices_unbound a)).
Local Notation count := (@symmetric_exponent_word_count n).

Local Lemma gt_7_22_unbound_coordinate i :
  symmetric_indices_unbound (gt_one_coordinate_multiindex i) = count [:: i].
Proof.
apply/ffunP=> j.
rewrite /symmetric_indices_unbound /gt_one_coordinate_multiindex
  /symmetric_exponent_word_count !ffunE /=.
by rewrite addn0 [i == j]eq_sym; case: (j == i).
Qed.

Lemma gt_7_22_single_coordinate_index (a : symmetric_indices n 1) :
  exists i : 'I_n, a = gt_one_coordinate_multiindex i.
Proof.
have hs : size (word a) = 1%N.
  by rewrite symmetric_monomial_word_size symmetric_indices_unbound_degree.
have he : count (word a) = symmetric_indices_unbound a.
  exact: symmetric_exponent_word_count_monomial.
case: (word a) hs he=> [|i s] //.
case: s=> [|j s] //= _ he.
exists i.
apply: (can_inj (@symmetric_indices_forgetK n 1)).
apply: val_inj.
by rewrite /= gt_7_22_unbound_coordinate he.
Qed.

Lemma gt_7_22_pair_coordinate_index (a : symmetric_indices n 2) :
  exists i j : 'I_n, a = gt_7_22_two_coordinate_multiindex i j.
Proof.
have hs : size (word a) = 2%N.
  by rewrite symmetric_monomial_word_size symmetric_indices_unbound_degree.
have he : count (word a) = symmetric_indices_unbound a.
  exact: symmetric_exponent_word_count_monomial.
case: (word a) hs he=> [|i s] //.
case: s=> [|j s] //.
case: s=> [|k s] //= _ he.
exists i,j.
apply: (can_inj (@symmetric_indices_forgetK n 2)).
rewrite /gt_7_22_two_coordinate_multiindex symmetric_indices_boundK.
by apply: val_inj; exact: esym he.
Qed.

End CoordinateMultiindices.
