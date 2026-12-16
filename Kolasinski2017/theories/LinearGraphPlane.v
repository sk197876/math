(** Kolasiński (2017), Remark 4.2, p. 867.
    The linear graph over an m-plane is again an m-plane. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanHomOperator LinearBasis SubspaceCarrier ModuleQuotient
  GrassmannSubspaces GrassmannHomogeneousSpace.
From Allard Require Import AllardOrthogonalProjectors AllardGrassmannSubspaces.
From Kolasinski2017 Require Import GraphSlopeProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LinearGraphPlane.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation bP := (@coordinate_basisP R n).
Local Notation bB := (@coordinate_basisP R m).
Local Notation proj := (is_orthogonal_projector hP bP m).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation ON := (@euclidean_operator_norm R n n).

Theorem kolasinski_2017_4_2 (t eta : H) :
  proj t -> (forall v, eta (t v) = eta v) -> (forall v, t (eta v) = 0) ->
  exists s : H, proj s /\
    (forall z, s z = z <-> kolasinski_2017_linear_graph t eta z) /\
    ON (s-t)^+2 = ON eta^+2/(1+ON eta^+2).
Proof.
move=> ht he heT.
pose W := orthogonal_projector_image ht.
have [e heB] := grassmann_proof W.
pose i := subspace_inclusion (grassmann_val W).
pose F := hom_as_linear (Id+eta).
pose j := linear_comp F i.
have hF w : F w = w+eta w.
  change ((Id+eta) w = w+eta w).
  by rewrite hom_addE hom_of_linearE.
have hw w (hwW : grassmann_val W w) : t w = w.
  have [v hv] := (orthogonal_projector_imageE ht w).1 hwW.
  by rewrite -hv (orthogonal_projector_idempotent ht).
have hJ y : t (j y) = i y.
  change (t (F (i y)) = i y).
  rewrite hF; exact: (kolasinski_2017_graph_components (hw _ (subspace_valP y)) (heT _)).1.
have hj : injective j.
  move=> a b hab; apply: subspace_val_injective.
  by rewrite -[subspace_val a](hJ a) -[subspace_val b](hJ b) hab.
pose S := GrassmannSubspace (linear_image_grassmann_pred heB hj).
pose s := grassmann_projection hB hP bB S.
have hs : proj s := grassmann_projection_orthogonal_projector hP bP S.
have hRange z : grassmann_val S z <-> kolasinski_2017_linear_graph t eta z.
  change ((exists y, j y = z) <-> kolasinski_2017_linear_graph t eta z).
  split.
  - move=> [a <-]; exists (i a); split.
    + exact: hw _ (subspace_valP a).
    + change (F (i a) = i a+eta (i a)); exact: hF.
  - move=> [w [hW ->]].
    have hV : grassmann_val W w := (orthogonal_projector_imageE ht w).2 (ex_intro _ w hW).
    exists (subspace_lift hV).
    change (F (subspace_val (subspace_lift hV)) = w+eta w).
    by rewrite subspace_liftE hF.
have hFix z : s z = z <-> kolasinski_2017_linear_graph t eta z.
  rewrite -hRange; split.
  - move=> hZ; rewrite -hZ; exact: (grassmann_projectionP hB hP bB S).1.
  - exact: grassmann_projection_fixed.
exists s; split=> //; split=> //.
exact: kolasinski_2017_4_2_projection_gap hs ht he heT hFix.
Qed.
End LinearGraphPlane.
