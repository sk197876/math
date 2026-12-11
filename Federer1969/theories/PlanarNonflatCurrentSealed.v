(** Federer (1969), 4.1.31, p. 390:
    opaque value of the original planar
    current. Its sole independent law is
    the literal derivative-integral and endpoint action;
    boundary, support and nonflatness are conclusions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces PlanarNonflatGeometry PlanarNonflatCurrentUP
  PlanarNonflatCurrentExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Module Type PlanarNonflatCurrentSignature.
(** Source for [value]: the actual original
    continuous planar one-current of p.390.
    See Federer 4.1.31, p. 390. *)
Parameter value : forall (R : realType) (h2 : (1+1:R)!=0),
  @current_space R h2 2%N (fun _ => True) (@planar_nonflat_domain_open R) 1%N.
(** Source for [laws]: the literal original
    all-test action; no structure conclusion is assumed.
    See Federer 4.1.31, p. 390. *)
Parameter laws : forall (R : realType) (h2 : (1+1:R)!=0),
  @is_planar_nonflat_current R h2 (@value R h2).
End PlanarNonflatCurrentSignature.
Module PlanarNonflatCurrent : PlanarNonflatCurrentSignature.
(** Source for [value]: seal only the
    proved independent existence witness.
    See Federer 4.1.31, p. 390. *)
Definition value (R : realType) (h2 : (1+1:R)!=0) :=
  projT1 (cid (@planar_nonflat_current_exists R h2)).
(** Source for [laws]: the opaque current
    satisfies its original action specification.
    See Federer 4.1.31, p. 390. *)
Lemma laws (R : realType) (h2 : (1+1:R)!=0) :
  @is_planar_nonflat_current R h2 (@value R h2).
Proof. exact: (projT2 (cid (@planar_nonflat_current_exists R h2))). Qed.
End PlanarNonflatCurrent.
