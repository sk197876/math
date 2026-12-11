(** Kolasiński (2026), 2.1 (mr:notation) and 2.3 (def:jacobian).

    The objects of the notational paragraph 2.1 for linear maps
    A ∈ Hom(R^n, R^{n+1}): the inner product A • B = trace(A^* ∘ B) and
    the norm |A| on Hom (Federer 1.7.9), the adjoint A^* (Federer 1.7.4),
    the vector J(A) = ⋆(A e_1 ∧ ⋯ ∧ A e_n), where ⋆ is the Hodge star
    of Federer 1.7.8 with respect to e_1 ∧ ⋯ ∧ e_{n+1}, and
    Y(A) = |A|^{-2} A ∘ A^*. Definition 2.3 sets J v(x) = J(D v(x)). *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates Hom InnerNorm Adjoint EuclideanHomInnerCharts HodgeMaps
  ExteriorMaps FiniteExteriorPowers ExteriorDeterminant ExteriorPowers
  ExteriorHomogeneousProducts EuclideanLinearMaps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section HsysNotation.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation hH := (@euclidean_hom_inner_productP R n n.+1).

(** Source for [hsys_top_vector]: the unit (n+1) vector
    e_1 ∧ ⋯ ∧ e_{n+1} of 2.1, with respect to which ⋆ is defined. *)
Definition hsys_top_vector :=
  e_lambda (@coordinate_basis R n.+1) (val (Lambda_top n.+1)).

(** Source for [hsys_source_top_vector]: the n vector e_1 ∧ ⋯ ∧ e_n of
    R^n; (∧_n A)(e_1 ∧ ⋯ ∧ e_n) = A e_1 ∧ ⋯ ∧ A e_n by 2.1 and
    Federer 1.3.1, p. 14. *)
Definition hsys_source_top_vector :=
  e_lambda (@coordinate_basis R n) (val (Lambda_top n)).

(** Source for [hsys_J]: 2.1, the definition
    J(A) = ⋆(A e_1 ∧ ⋯ ∧ A e_n), A ∈ Hom(R^n, R^{n+1}). The Hodge star
    maps ∧_n R^{n+1} to ∧_{(n+1)-n} R^{n+1}; the degree is rewritten as 1
    and ∧_1 R^{n+1} is identified with R^{n+1} as in Federer 1.3.1,
    p. 13. *)
Definition hsys_J (A : Hom X Z) : Z :=
  @exterior_first_inverse _ Z (exterior_reindex (subSnn n)
    (hodge_vector (euclidean_two_nonzero R) hZ hsys_top_vector (leqnSn n)
      (exterior_power_map (hom_as_linear A) n hsys_source_top_vector))).

(** Source for [hsys_hom_inner]: 2.1, A • B = trace(A^* ∘ B), the
    inner product of Federer 1.7.9, p. 35. *)
Definition hsys_hom_inner (A B : Hom X Z) : R :=
  @euclidean_hom_inner_product R n n.+1 A B.

(** Source for [hsys_hom_norm]: 2.1, |A| = (A • A)^{1/2}. *)
Definition hsys_hom_norm (A : Hom X Z) : R := inner_norm hH A.

(** Source for [hsys_adjoint]: 2.1, the adjoint A^* ∈ Hom(R^{n+1}, R^n),
    Federer 1.7.4, p. 30. *)
Definition hsys_adjoint (A : Hom X Z) : Hom Z X :=
  hom_of_linear (inner_adjoint hX hZ (@coordinate_basisP R n)
    (hom_as_linear A)).

(** Source for [hsys_Y]: 2.1, Y(A) = |A|^{-2} A ∘ A^* for A ≠ 0. For
    A = 0 the formula gives 0, a value that 2.1 leaves unspecified and
    that is never used. *)
Definition hsys_Y (A : Hom X Z) : Hom Z Z :=
  (hsys_hom_norm A ^+ 2)^-1 *: hom_comp A (hsys_adjoint A).

(** Source for [hsys_map_J]: 2.3 (def:jacobian), J v(x) = J(D v(x)) for
    x in the domain of D v; the differential is given as the map [Dv]. *)
Definition hsys_map_J (Dv : X -> Hom X Z) (x : X) : Z := hsys_J (Dv x).

End HsysNotation.
