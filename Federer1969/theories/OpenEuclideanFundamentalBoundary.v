(** Federer (1969), 4.1.7, p. 357,
    used in 4.1.31, p. 391:
    the Euclidean current has zero
    boundary on every original open
    domain. Restriction introduces no boundary
    faces inside that domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary CurrentOpenRestriction
  CurrentOpenRestrictionBoundary EuclideanFundamentalCurrent CurrentOpenConstantDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [euclidean_fundamental_current_open_boundary_zero]:
    boundary E^n=0 for positive n,
    4.1.7, p. 357; this remains
    true on the transverse open
    cube of 4.1.31, p. 391. *)
Theorem euclidean_fundamental_current_open_boundary_zero
    (R : realType) (h2 : (1+1:R)!=0) j
    (U : set (R_n R j.+1))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R j.+1)) U x) :
  @current_boundary R h2 j.+1 j U hU
    (@euclidean_fundamental_current_open R h2 j.+1 U hU)=0.
Proof.
rewrite euclidean_fundamental_current_open_restriction
  -current_open_restriction_boundary euclidean_fundamental_current_boundary_zero.
exact: lin0 (hom_linear _).
Qed.
