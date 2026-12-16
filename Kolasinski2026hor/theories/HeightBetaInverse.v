(** MK2, Lemma 4.4. Invert the restriction of the difference
    between the tangent projector and the shape operator to the
    tangent plane, and show that the differential of the nearest
    point vanishes on the normal directions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities EuclideanHomOperator FiniteCoordinates HomSpaceTopology
  ModuleQuotient NormDifferentialUP EuclideanSmallLinearInverse.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightBetaInverse.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation Id := (hom_of_linear (linear_id X)).

Lemma mk2_height_beta_inverse (T : subspace X) (p g : H) :
  (forall u, T u -> p u = u) -> (forall u, T (g u)) -> ON g < 1 ->
  exists J : H, norm_bounded_linear N N J /\
    (forall u, T u -> T (J u)) /\
    (forall u, T u -> J ((p-g) u) = u /\ (p-g) (J u) = u).
Proof.
move=> hpFix hg hg1.
pose A := Id-g.
have hA u : A u = u-g u by rewrite /A (linB (hom_eval_linear u)) hom_of_linearE.
have hBound u : N (A u-u) <= ON g*N u.
  rewrite hA addrAC subrr add0r inner_normN.
  exact: (@hom_operator_norm_bound R X X P P hP hP n (@coordinate_basis R n) (@coordinate_basisP R n) g u).
have [J [hJ [hAJ hJA]]] := @euclidean_small_linear_inverse R n A (ON g) hg1 hBound.
have hJT u (hu : T u) : T (J u).
  have h := congr1 (fun t : X=>t+g (J u)) (hJA u).
  have he : J u = u+g (J u).
    change (A (J u)+g (J u) = u+g (J u)) in h.
    by rewrite hA subrK in h.
  by rewrite he; exact: subspace_add hu (hg _).
have hBeta u (hu : T u) : (p-g) u = A u.
  by rewrite (linB (hom_eval_linear u)) hpFix // hA.
exists J; split=> //; split=> //.
move=> u hu; split.
- by rewrite hBeta // hAJ.
- by rewrite (hBeta _ (hJT u hu)) hJA.
Qed.

(** A vector fixed by a map of operator norm less than one is zero;
    in Lemma 4.4 this gives the differential of the displacement on
    the normal directions. *)
Lemma mk2_height_contraction_fixed_zero (g : H) (w : X) : ON g < 1 -> g w = w -> w = 0.
Proof.
move=> hg1 hw.
have hb := @hom_operator_norm_bound R X X P P hP hP n (@coordinate_basis R n) (@coordinate_basisP R n) g w.
rewrite hw in hb.
have h0 := inner_norm_nonnegative hP w.
have hle : N w <= 0.
  have hprod : (1 - ON g) * N w <= 0 by rewrite mulrBl mul1r subr_le0.
  by rewrite pmulr_rle0 ?subr_gt0 in hprod.
by apply/eqP; rewrite -(inner_norm_eq0 hP) eq_le hle h0.
Qed.
End HeightBetaInverse.
