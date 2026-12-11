(** Federer (1969), 5.2.3, p. 537: the equations in coordinates
    obtained by expanding both gradients in the standard rank-one
    basis of the space of linear maps. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanRankOneInner CoordinateProjection
  FieldCoordinateExpansion LinearBasis CoefficientCoordinates SymmetricForms
  SymmetricFormListSlots BilinearFiniteCoordinates EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section Coordinates.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation e := (fun q : I => euclidean_rank_one_hom (ex q.1) (ey q.2)).
Local Notation coeff := (fun (L : H) (q : I) => L (ex q.1) q.2).

(** Source for [elliptic_coordinate_hom_expansion]: the
    standard linear maps Xi Yj used in Federer 5.2.3, p. 537,
    give the coefficients of a linear map as its matrix entries
    in the original orthonormal bases. *)
Lemma elliptic_coordinate_hom_expansion (L : H) :
  L = \sum_(q : I) coeff L q *: e q.
Proof.
pose S := (\sum_(q : I) coeff L q *: e q : H).
apply: hom_ext => x.
have hBasis i : L (ex i) = S (ex i).
  have hPair : (\sum_(q : I) (coeff L q *: e q) (ex i)) =
      \sum_(j < m) \sum_(l < k) (coeff L (j,l) *: e (j,l)) (ex i).
    symmetry; rewrite pair_bigA.
    by apply: eq_bigr=> -[j l] _.
  rewrite /S hom_sum_coefficientsE hPair.
  have hEntry j l : (coeff L (j,l) *: e (j,l)) (ex i) =
      if i == j then L (ex j) l *: ey l else 0.
    rewrite hom_scaleE.
    change (L (ex j) l *: (euclidean_inner_product (ex i) (ex j) *:
      ey l) = if i == j then L (ex j) l *: ey l else 0).
    have hE : euclidean_inner_product (ex i) (ex j) = (if i == j then 1 else 0).
      by rewrite euclidean_inner_basis /coordinate_basis ffunE eq_sym.
    rewrite hE.
    by case: (i == j); rewrite ?scale0r ?scaler0 ?scale1r.
  have hEntries :
      (\sum_(j < m) \sum_(l < k) (coeff L (j,l) *: e (j,l)) (ex i)) =
      \sum_(j < m) \sum_(l < k) (if i == j then L (ex j) l *: ey l else 0).
    apply: eq_bigr=> j _.
    by apply: eq_bigr=> l _; exact: hEntry j l.
  rewrite hEntries (bigD1 i) //= [X in _ + X]big1 ?addr0.
  - transitivity (\sum_(l < k) L (ex i) l *: ey l).
      symmetry; exact: field_coordinate_expansion.
    by apply: eq_bigr=> l _; rewrite eqxx.
  - move=> j hji; apply: big1=> l _.
    by rewrite eq_sym (negbTE hji).
have h := basis_linear_ext (@coordinate_basisP R m)
  (hom_as_linear L) (hom_as_linear S) (fun i => hBasis i) x.
by rewrite !hom_as_linearE in h.
Qed.

(** Source for [elliptic_coordinate_energy]: the summand
    involving Ai,j;k,l in the equivalent integral identity
    of Federer 5.2.3, p. 537. Both coordinates refer to the
    actual linear maps supplied to the two-form. *)
Theorem elliptic_coordinate_energy (A : S_m H R^o 2) (L K : H) :
  elliptic_form_value A L K =
    \sum_(p : I) \sum_(q : I)
      coeff L p * coeff K q * elliptic_form_value A (e p) (e q).
Proof.
rewrite [L in LHS]elliptic_coordinate_hom_expansion
  [K in LHS]elliptic_coordinate_hom_expansion.
exact (@bilinear_finite_expansion R H (elliptic_form_value A)
  (elliptic_form_symmetric_bilinear A).1 [the finType of I] [the finType of I]
  e e (coeff L) (coeff K)).
Qed.
End Coordinates.
