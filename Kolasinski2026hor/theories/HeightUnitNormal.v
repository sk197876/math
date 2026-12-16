(** MK2, Remark 4.9. A tangent projector of rank m<n has a
    nonzero normal displacement, which can be normalised. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerNormalization InnerMetric
  HilbertFormCompactness RealNormUP FiniteCoordinates TraceCyclic NormalConeUP EuclideanSubmanifoldUP.
From Allard Require Import AllardOrthogonalProjectors AllardOrthogonalComplement
  AllardFiniteTangentProjector AllardFiniteMeanCurvature.
From MK2 Require Import HeightTangentDistance.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightUnitNormal.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation bP := (@coordinate_basisP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation nu := (@allard_finite_normal_projector R n m).
Local Notation id := (hom_of_linear (linear_id X)).
Local Notation Nor M a := (inner_normal_cone N P M a).

Lemma mk2_height_tangent_projector_not_identity (M : set X) (a : X) :
  (m<n)%N -> @is_euclidean_submanifold R n m 2%N M -> M a -> tau M a != id.
Proof.
move=> hmn hM ha.
apply/eqP=> he.
have [_ _ hTr] := @allard_finite_tangent_projector_rank R n m M 2%N a isT hM ha.
rewrite he in hTr.
have hI := @trace_orthonormal_identity R X P hP n (@coordinate_basis R n) bP.
rewrite hI in hTr.
have hEq : n=m by apply/eqP; rewrite -(@eqr_nat R n m) hTr eqxx.
by move: hmn; rewrite hEq ltnn.
Qed.

Lemma mk2_height_unit_normal_exists (M : set X) (a : X) :
  (m<n)%N -> @is_euclidean_submanifold R n m 2%N M -> M a ->
  exists v : X, Nor M a v /\ N v = 1.
Proof.
move=> hmn hM ha.
have hNo := mk2_height_tangent_projector_not_identity hmn hM ha.
have [v hv] : exists v, nu M a v != 0.
  apply: contrapT=> hAll.
  move/eqP: hNo; apply.
  apply: hom_ext=> v.
  have hV : nu M a v=0.
    case: (eqVneq (nu M a v) 0)=> // hNe.
    exfalso; exact (hAll (ex_intro _ v hNe)).
  rewrite mk2_height_normal_projectorE in hV.
  by apply/eqP; rewrite eq_sym -subr_eq0 hV eqxx.
pose w := nu M a v.
exists (inner_normalize hP w); split; last exact (@inner_normalize_norm R X P hP w hv).
have hW := (@allard_finite_normal_projector_specification R n m M 2%N a isT hM ha v).1.
move=> z hz; rewrite /inner_normalize (bilZl (inner_bilinear hP)).
change ((N w)^-1*P w z<=0).
have hN : 0<=(N w)^-1 by rewrite invr_ge0 inner_norm_nonnegative.
exact: mulr_ge0_le0 hN (hW z hz).
Qed.
End HeightUnitNormal.
