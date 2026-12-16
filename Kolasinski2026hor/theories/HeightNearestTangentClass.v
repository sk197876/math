(** MK2, Corollary 4.8. The tangent projector at the nearest
    point is class one on the tube, by composition with its local
    extensions from Allard 2.5. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm HilbertFormCompactness RealNormUP EuclideanHomOperator
  NormRegularity NormRegularityOperations NormRegularityLocal InnerNearestUP.
From Allard Require Import AllardFiniteTangentProjector AllardFiniteTangentProjectorClass.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestClass HeightTube.
From MK2 Require Import HeightCurvatureBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightNearestTangentClass.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation NH := (@euclidean_operator_norm_is_norm R n n).
Local Notation U := (@mk2_height_tube R n m).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation tau := (@allard_finite_tangent_projector R n m).

Lemma mk2_height_nearest_tangent_class_one (M : set X) :
  @mk2_4_1_height_setup R n m M ->
  norm_class NX NH (U M) (fun x=>tau M (npp M x)) 1%N.
Proof.
move=> hM.
have hNear := (@mk2_height_nearest_class_one R n m M hM).1.
have hMem y (hy : U M y) : M (npp M y) :=
  inner_nearest_member_law (federer1959_nearest_point_specification (mk2_height_tube_nearest hy)).1.
apply: norm_class_local_representatives=> x hx.
have [V [F [hV [hF hAgree]]]] := @allard_finite_tangent_projector_class_one R n m M hM.1
  (npp M x) (hMem x hx).
pose W := [set y | U M y /\ V (npp M y)].
exists W,(fun y=>F (npp M y)); split; first exact: conj hx hV.
split; first by move=> y hy; exact: hy.1.
split; first exact: norm_class_composition hNear hF.
by move=> y [hy hyV]; exact: esym (hAgree (npp M y) (hMem y hy) hyV).2.
Qed.
End HeightNearestTangentClass.
