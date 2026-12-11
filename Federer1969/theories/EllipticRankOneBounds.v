(** Federer (1969), 5.2.3, pp. 534–535: the Legendre bound
    on rank-one directions becomes a bound on all directions
    when the domain or the range has dimension one. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanRankOneInner
  InnerNorm LinearBasis CoordinateProjection SymmetricForms FieldCoordinateExpansion
  EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [elliptic_rank_one_norm_squared]: the
    squared product |xi|² |y|² of Federer 5.2.3, p. 534,
    is the actual Hom length of the map xi y. *)
Lemma elliptic_rank_one_norm_squared (R : realType) m k
    (w : R_n R m) (y : R_n R k) :
  (inner_norm (@euclidean_hom_inner_productP R m k)
    (euclidean_rank_one_hom w y)) ^+ 2 =
  (inner_norm (@euclidean_inner_productP R m) w) ^+ 2 *
  (inner_norm (@euclidean_inner_productP R k) y) ^+ 2.
Proof.
by rewrite !inner_norm_sqr euclidean_rank_one_inner_pairing.
Qed.

(** Source for [elliptic_one_coordinate_synthesis]: the
    one-dimensional specialization of the coordinate basis
    expansion in Federer 1.4.5, p. 21, used at p. 535. *)
Lemma elliptic_one_coordinate_synthesis (R : realType) (x : R_n R 1) :
  x = x ord0 *: (@coordinate_basis R 1 ord0).
Proof.
symmetry.
by have h := @field_coordinate_expansion R 1 x; rewrite big_ord1 in h.
Qed.

(** Source for [elliptic_hom_from_line_rank_one]: if m = 1,
    every linear direction in Federer 5.2.3, p. 535,
    has rank at most one. *)
Lemma elliptic_hom_from_line_rank_one (R : realType) k
    (L : Hom (R_n R 1) (R_n R k)) :
  exists (w : R_n R 1) (y : R_n R k), L = euclidean_rank_one_hom w y.
Proof.
pose e : R_n R 1 := @coordinate_basis R 1 ord0.
exists e, (L e).
apply: hom_ext=> x.
change (L x = euclidean_inner_product x e *: L e).
rewrite euclidean_inner_basis.
have h := congr1 (hom_as_linear L) (elliptic_one_coordinate_synthesis x).
by rewrite /e linearZ !hom_as_linearE in h.
Qed.

(** Source for [elliptic_hom_to_line_rank_one]: if n-m = 1,
    every linear direction in Federer 5.2.3, p. 535,
    has rank at most one. *)
Lemma elliptic_hom_to_line_rank_one (R : realType) m
    (L : Hom (R_n R m) (R_n R 1)) :
  exists (w : R_n R m) (y : R_n R 1), L = euclidean_rank_one_hom w y.
Proof.
pose w : R_n R m := [ffun i => L (@coordinate_basis R m i) ord0].
pose e : R_n R 1 := @coordinate_basis R 1 ord0.
exists w, e.
have he := @basis_linear_ext R 'I_m (R_n R m) (@coordinate_basis R m)
  (@coordinate_basisP R m) (R_n R 1) (hom_as_linear L)
  (hom_as_linear (euclidean_rank_one_hom w e)).
have hBasis i : L (@coordinate_basis R m i) =
    euclidean_rank_one_hom w e (@coordinate_basis R m i).
  change (L (@coordinate_basis R m i) =
    euclidean_inner_product (@coordinate_basis R m i) w *: e).
  rewrite euclidean_inner_symmetric euclidean_inner_basis /w ffunE.
  exact: elliptic_one_coordinate_synthesis.
apply: hom_ext=> x.
have hEq := he (fun i => hBasis i) x.
by rewrite !hom_as_linearE in hEq.
Qed.

(** Source for [elliptic_rank_one_bound_in_line_dimension]:
    the pointwise bound in Federer 5.2.3, p. 535, when
    the domain or the range is one dimensional. *)
Theorem elliptic_rank_one_bound_in_line_dimension (R : realType) m k
    (A : S_m (Hom (R_n R m) (R_n R k)) R^o 2) (c : R) :
  m = 1%N \/ k = 1%N ->
  (forall (w : R_n R m) (y : R_n R k),
    c * (inner_norm (@euclidean_inner_productP R m) w) ^+ 2 *
      (inner_norm (@euclidean_inner_productP R k) y) ^+ 2 <=
    elliptic_form_value A (euclidean_rank_one_hom w y)
      (euclidean_rank_one_hom w y)) ->
  forall L : Hom (R_n R m) (R_n R k),
    c * (inner_norm (@euclidean_hom_inner_productP R m k) L) ^+ 2 <=
    elliptic_form_value A L L.
Proof.
move=> hDim hLeg L.
have [w [y ->]] : exists (w : R_n R m) (y : R_n R k),
    L = euclidean_rank_one_hom w y.
  case: hDim => he.
  - move: L; rewrite he; exact: elliptic_hom_from_line_rank_one.
  - move: L; rewrite he; exact: elliptic_hom_to_line_rank_one.
by rewrite elliptic_rank_one_norm_squared mulrA; exact: hLeg.
Qed.
