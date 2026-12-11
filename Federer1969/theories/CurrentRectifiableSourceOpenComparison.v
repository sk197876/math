(** Federer (1969), 4.1.31(2), p. 390:
    compare actual Hausdorff density actions
    on an open overlap. Only the
    coefficient values in that open set
    enter its tests. Reuse the exact
    zero extension of 4.1.1, p. 345,
    and integral uniqueness of 2.4.4,
    p. 82. No ambient Radon hypothesis
    or global mass bound is required. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms
  CurrentSpaces CurrentOpenRestriction CurrentRectifiableSourceUP
  CurrentRectifiableSourceOpenRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_source_open_comparison]:
    the actual original currents agree
    on the open domain where their
    original Hausdorff coefficients agree,
    as used for the local comparisons
    in 4.1.31(2), p. 390.
    The coefficient functions need no
    equality away from that domain. *)
Theorem current_rectifiable_source_open_comparison
    (R : realType) (h2 : (1+1 : R) != 0) n m
    (U O : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hO : forall x, O x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) O x)
    (hOU : O `<=` U)
    (g h : R_n R n -> exterior_power (R_n R n) m)
    (S : @current_space R h2 n U hU m)
    (T : @current_space R h2 n O hO m) :
  @is_current_rectifiable_source R h2 n m U hU g S ->
  @is_current_rectifiable_source R h2 n m O hO h T ->
  (forall x, O x -> g x=h x) ->
  @current_open_restriction R h2 n m O U hO hU hOU S=T.
Proof.
move=> hS hT hOn.
have hRestricted := @current_rectifiable_source_open_restriction_agreement
  R h2 n m U O hU hO hOU g h S hS hOn.
exact: (@current_rectifiable_source_unique R h2 n m O hO h
  (@current_open_restriction R h2 n m O U hO hU hOU S) T hRestricted hT).
Qed.
