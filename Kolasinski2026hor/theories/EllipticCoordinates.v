(** MK2, Remark 6.4, p. 17. The flux in each entry of the
    coordinate divergence in the standard orthonormal bases. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanRankOneInner EuclideanCoordinateTopology FiniteCoordinates EllipticSystemForms EllipticIntegrationByParts
  SymmetricForms Bilinear EllipticSymbolOperator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section EllipticCoordinates.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Local Notation slot i j := (r1 (e i) (v j)).
Local Notation entry F i j := ((F (e i)) j).

(** The nonlinear flux component in the second identity of 6.4
    is the evaluation of the covector on the rank-one basis matrix. *)
Lemma mk2_6_4_covector_components (L : Hom H R^o) (F : H) :
  L F = \sum_(i < m) \sum_(j < k) entry F i j * L (slot i j).
Proof.
rewrite [in LHS](hom_rank_one_sum F) linear_sum.
apply: eq_bigr=> i _.
rewrite -[in LHS](euclidean_coordinate_expansion (F (e i))).
rewrite (linear_fun_sum (rank_one_linear (e i))) linear_sum.
apply: eq_bigr=> j _.
by rewrite (linZ (rank_one_linear (e i))) linearZ.
Qed.

(** The linear flux entry inside the derivative in the first
    coordinate identity of 6.4. *)
Lemma mk2_6_4_linear_flux_component (A : S_m H R^o 2) (F : H)
    (i : 'I_m) (j : 'I_k) :
  elliptic_form_value A (slot i j) F =
  \sum_(a < m) \sum_(b < k) elliptic_coefficient A i j a b * entry F a b.
Proof.
pose action (z : H) := (elliptic_form_value A (slot i j) z : R^o).
have hL : linear action.
  by move=> c a b; rewrite /action (bilDr (elliptic_form_symmetric_bilinear A).1)
    (bilZr (elliptic_form_symmetric_bilinear A).1).
pose L : Hom H R^o := @HomMap R H R^o action (introT (asboolP _) hL).
have Lval z : L z = elliptic_form_value A (slot i j) z by [].
rewrite -(Lval F) mk2_6_4_covector_components.
apply: eq_bigr=> a _; apply: eq_bigr=> b _.
by rewrite Lval /elliptic_coefficient mulrC.
Qed.

(** Pairing a gradient with the linear flux is the sum of the
    coordinate pairings used before integrating by parts in 6.4. *)
Lemma mk2_6_4_linear_pairing_components (A : S_m H R^o 2) (G F : H) :
  elliptic_form_value A G F =
  \sum_(i < m) \sum_(j < k) entry G i j *
    (\sum_(a < m) \sum_(b < k) elliptic_coefficient A i j a b * entry F a b).
Proof.
pose action (z : H) := (elliptic_form_value A z F : R^o).
have hL : linear action.
  by move=> c a b; rewrite /action (bilDl (elliptic_form_symmetric_bilinear A).1)
    (bilZl (elliptic_form_symmetric_bilinear A).1).
pose L : Hom H R^o := @HomMap R H R^o action (introT (asboolP _) hL).
have Lval z : L z = elliptic_form_value A z F by [].
rewrite -(Lval G) mk2_6_4_covector_components.
apply: eq_bigr=> i _; apply: eq_bigr=> j _.
by rewrite Lval mk2_6_4_linear_flux_component.
Qed.
End EllipticCoordinates.
