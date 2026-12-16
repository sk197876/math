(** Kolasiński and Menne (2017), Lemma 3.1(1)–(3).
    The relative derivative of the tangent projector gives the
    second fundamental form. The two orthogonal blocks determine
    its ambient pairing and its operator norm. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm HilbertFormCompactness RealNormUP EuclideanHomOperator FiniteCoordinates ModuleQuotient
  GrassmannSubspaces SubspaceCarrier GrassmannHomogeneousSpace LinearGrassmannAction
  NormDifferentialUP NormFiniteLinearBound NormOperatorNorm NormRegularity NormClassOneUP
  EuclideanSubmanifoldUP TangentConeUP PartialFunctionUP RelativeDifferential RelativeDifferentialUP
  CriticalRelativeDifferentialLaws.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardFiniteTangentProjectorClass.
From KolasinskiMenne2017 Require Import ProjectionDerivativePairing ProjectionDerivativeNorm SecondFormNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SecondFundamentalFormProjector.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation GN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation Q := (@euclidean_inner_product R m).
Local Notation hQ := (@euclidean_inner_productP R m).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation Tan M z := (norm_tangent_cone N M z).
Local Notation e := (@coordinate_basis R m).
Local Notation he := (@coordinate_basisP R m).

Theorem kolasinski_menne_2017_3_1 (M : set X) (x : X) (B : X -> X -> X) :
  @is_euclidean_submanifold R n m 2 M -> M x ->
  @is_local_second_fundamental_form R n M x B ->
  exists (d : partial_function X H) (D : Hom X H)
      (hD : norm_bounded_linear N ON D),
    partial_function_graph (@relative_norm_differential R X H N ON GN GO M M (tau M)) x d /\
    (forall u, partial_function_graph d (tau M x u) (D u)) /\
    (forall u v, Tan M x u -> Tan M x v -> B u v = D v u) /\
    (forall u v w, P (D u v) w =
      P (B (tau M x u) (tau M x v)) w + P (B (tau M x u) (tau M x w)) v) /\
    km_3_1_second_form_norm (Tan M x) B = (norm_operator_norm GN GO hD)%:E.
Proof.
move=> hM hx hB.
have [U [F [hxU [hFC hAgree]]]] := @allard_finite_tangent_projector_class_one R n m M hM x hx.
have hF z (hz : M z) (hzU : U z) : F z = tau M z := esym (hAgree z hz hzU).2.
have [DF hDF] := (@norm_class_firstP R X H N ON GN GO U F).1 hFC.
have hDx := norm_class_one_differential hDF hxU.
have [d [hd hdE]] := @critical_relative_differential_from_extension R X H N ON GN GO
  U M F (tau M) x (DF x) hx (fun z hz hzU=>esym (hF z hz hzU)) hDx.
have [hForm hPair] := @km_3_1_projector_differential_pairings R n m M U F x (DF x) B
   hM hx hF hDx hB.
pose p := tau M x.
pose D := hom_comp (DF x) p.
have hD := @norm_finite_linear_bounded R X H N ON GN GO n (@coordinate_basis R n)
  (@coordinate_basisP R n) D.
have [_ [W [hW hp]]] := @allard_finite_tangent_projector_specification R n m M 2%N x
  (ltac:(by [])) hM hx.
pose pr := @grassmann_projection R Y X Q P hQ hP m e he W.
have hpE : p = pr := @grassmann_projection_unique R X P hP m W p pr hp
  (@grassmann_projectionP R Y X Q P hQ hP m e he W).
have hTan0 : Tan M x 0 by rewrite hW; exact: subspace_zero.
have hTanLin r u v (hu : Tan M x u) (hv : Tan M x v) : Tan M x (r *: u + v).
  move: hu hv; rewrite hW=> hu hv.
  exact: subspace_add (subspace_scale r hu) hv.
have hIm v : Tan M x (p v) by rewrite hW; exact: hp.1.
have hFix v (hv : Tan M x v) : p v = v.
  rewrite hpE; apply: (@grassmann_projection_fixed R Y X Q P hQ hP m e he W).
  by rewrite -hW.
have hLe v : N (p v) <= N v.
  rewrite hpE; exact: (@grassmann_projection_norm_le R Y X Q P hQ hP m e he W v).
have hPyth v : N (p v)^+2 + N (v-p v)^+2 = N v^+2.
  rewrite hpE; exact: esym (@grassmann_projection_pythagoras R Y X Q P hQ hP m e he W v).
have [hSym hBlin hNorm _] := hB.
have hNorm' u v w (hu : Tan M x u) (hv : Tan M x v) (hw : Tan M x w) : P (B u v) w = 0.
  by rewrite (inner_symmetric hP); exact: hNorm hu hv hw.
exists d,D,hD; split=> //; split.
- move=> u; apply/(hdE _ _); by rewrite /D hom_compE; split=> //; exact: hIm.
- split.
  + by move=> u v hu hv; rewrite /D hom_compE hFix // hForm.
  + split; first by move=> u v w; rewrite /D hom_compE hPair.
    exact (@km_3_1_projector_derivative_norm R n (Tan M x) p (DF x) B hD
      hTan0 hTanLin hIm hFix hLe hPyth hSym hBlin hNorm' hForm hPair).
Qed.
End SecondFundamentalFormProjector.
