(** Menne (2010), 2.2, p. 374. The affine seminorm |f| is the
    Euclidean length of the Hilbert norms of the component
    differentials. The component permutation preserves it. *)
From mathcomp Require Import all_boot all_order all_algebra perm reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates HomInner.
From Menne2010 Require Import AffineMultiplePoints AffineSheetRepresentation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section AffineSheetNorm.
Variables (R : realType) (n m Q : nat).
Local Notation L := (Hom (R_n R n) (R_n R m)).
Local Notation Hilbert := (hom_norm (@euclidean_inner_productP R n)
  (@euclidean_inner_productP R m) (@coordinate_basisP R n)).

Definition menne_affine_seminorm (F : 'I_Q -> L) : R :=
  Num.sqrt (\sum_i (Hilbert (F i)) ^+ 2).

Theorem menne_affine_seminorm_representation_invariant
    (a b : 'I_Q -> R_n R m) (F G : 'I_Q -> L) :
  (forall x, menne_affine_multiple_point a F x =
    menne_affine_multiple_point b G x) ->
  menne_affine_seminorm F = menne_affine_seminorm G.
Proof.
move=> /menne_affine_sheet_permutation [p permutation].
rewrite /menne_affine_seminorm; congr Num.sqrt.
rewrite [RHS](reindex_inj (@perm_inj _ p)).
by apply: eq_bigr=> i _; rewrite (permutation i).2.
Qed.

End AffineSheetNorm.
