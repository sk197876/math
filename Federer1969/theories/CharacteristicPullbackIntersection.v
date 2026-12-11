(** Federer (1969), 4.1.28, p. 385:
    the characteristic of A intersect f-inverse(B)
    is the original pointwise product. This elementary
    identity preserves every source point and supplies
    the exact characteristic multivector relation used
    in the first-action support trimming. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import CharacteristicFunctionUP CharacteristicFunctionSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [characteristic_pullback_intersection_product]:
    the literal source-set intersection in the proof
    of 4.1.28, p. 385. No measurability
    or regularity assumption is needed for this
    pointwise algebraic identity. *)
Lemma characteristic_pullback_intersection_product (R : realType)
    (X Y : Type) (A : set X) (B : set Y) (f : X -> Y) x :
  @CharacteristicFunction.value R X [set z | A z /\ B (f z)] x=
    @CharacteristicFunction.value R Y B (f x)*@CharacteristicFunction.value R X A x.
Proof.
pose C := [set z | A z /\ B (f z)].
pose hA := @CharacteristicFunction.laws R X A.
pose hB := @CharacteristicFunction.laws R Y B.
pose hC := @CharacteristicFunction.laws R X C.
case: (pselect (A x))=> hxA; case: (pselect (B (f x)))=> hxB.
- by rewrite (characteristic_on_set hC (conj hxA hxB))
    (characteristic_on_set hA hxA) (characteristic_on_set hB hxB) mul1r.
- have hNotC : ~C x by move=> h; exact: hxB h.2.
  by rewrite (characteristic_off_set hC hNotC) (characteristic_off_set hB hxB) mul0r.
- have hNotC : ~C x by move=> h; exact: hxA h.1.
  by rewrite (characteristic_off_set hC hNotC) (characteristic_off_set hA hxA) mulr0.
- have hNotC : ~C x by move=> h; exact: hxA h.1.
  by rewrite (characteristic_off_set hC hNotC) (characteristic_off_set hA hxA) mulr0.
Qed.
