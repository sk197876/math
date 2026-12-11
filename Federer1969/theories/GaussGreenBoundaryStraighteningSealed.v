(** Federer (1969), 4.1.31, p. 391:
    an opaque global coordinate reduction
    with its independent centre, inverse
    and exact-face laws. The hidden
    existence witness is not a
    public chart representation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanSubmanifoldUP
  GaussGreenBoundaryStraighteningUP GaussGreenBoundaryStraighteningExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module Type GaussGreenBoundaryStraighteningSignature.
(** Source for [forward]: the global
    original class-one coordinate change in
    4.1.31, p. 391. *)
Parameter forward : forall (R : realType) j (B : set (R_n R (j+1)%N)) b,
  @is_euclidean_submanifold R (j+1)%N j 1%N B -> B b ->
  R_n R (j+1)%N->R_n R j.+1.
(** Source for [inverse]: the actual
    inverse coordinate map in 4.1.31,
    p. 391. *)
Parameter inverse : forall (R : realType) j (B : set (R_n R (j+1)%N)) b,
  @is_euclidean_submanifold R (j+1)%N j 1%N B -> B b ->
  R_n R j.+1->R_n R (j+1)%N.
(** Source for [laws]: the original
    independent global diffeomorphism, centre and
    exact first-coordinate face laws,
    4.1.31, p. 391. *)
Parameter laws : forall (R : realType) j (B : set (R_n R (j+1)%N)) b
    (hB : @is_euclidean_submanifold R (j+1)%N j 1%N B) (hb : B b),
  @is_gauss_green_boundary_straightening R j B b
    (@forward R j B b hB hb) (@inverse R j B b hB hb).
End GaussGreenBoundaryStraighteningSignature.

Module GaussGreenBoundaryStraightening : GaussGreenBoundaryStraighteningSignature.
(** Source for [maps_exists]: package the
    proved two-map existence for an
    internal witness, supporting 4.1.31,
    p. 391. This helper remains
    hidden by the public signature. *)
Local Lemma maps_exists (R : realType) j (B : set (R_n R (j+1)%N)) b
    (hB : @is_euclidean_submanifold R (j+1)%N j 1%N B) (hb : B b) :
  exists maps : ((R_n R (j+1)%N->R_n R j.+1)*
      (R_n R j.+1->R_n R (j+1)%N))%type,
    @is_gauss_green_boundary_straightening R j B b maps.1 maps.2.
Proof.
have [F [g hMaps]] := @gauss_green_boundary_straightening_exists R j B b hB hb.
exists (F,g); exact: hMaps.
Qed.

(** Source for [maps]: hide the
    proved original coordinate witness,
    4.1.31, p. 391. *)
Local Definition maps (R : realType) j (B : set (R_n R (j+1)%N)) b
    (hB : @is_euclidean_submanifold R (j+1)%N j 1%N B) (hb : B b) :=
  cid (@maps_exists R j B b hB hb).

(** Source for [forward]: expose only
    the original forward coordinate map,
    4.1.31, p. 391. *)
Definition forward (R : realType) j (B : set (R_n R (j+1)%N)) b
    (hB : @is_euclidean_submanifold R (j+1)%N j 1%N B) (hb : B b) :
    R_n R (j+1)%N->R_n R j.+1 :=
  (projT1 (@maps R j B b hB hb)).1.

(** Source for [inverse]: expose only
    the original inverse coordinate map,
    4.1.31, p. 391. *)
Definition inverse (R : realType) j (B : set (R_n R (j+1)%N)) b
    (hB : @is_euclidean_submanifold R (j+1)%N j 1%N B) (hb : B b) :
    R_n R j.+1->R_n R (j+1)%N :=
  (projT1 (@maps R j B b hB hb)).2.

(** Source for [laws]: the opaque
    maps retain the independently proved
    original coordinate laws, 4.1.31,
    p. 391. *)
Lemma laws (R : realType) j (B : set (R_n R (j+1)%N)) b
    (hB : @is_euclidean_submanifold R (j+1)%N j 1%N B) (hb : B b) :
  @is_gauss_green_boundary_straightening R j B b
    (@forward R j B b hB hb) (@inverse R j B b hB hb).
Proof. exact: (projT2 (@maps R j B b hB hb)). Qed.
End GaussGreenBoundaryStraightening.
