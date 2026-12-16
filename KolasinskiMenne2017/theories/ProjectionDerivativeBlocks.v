(** Kolasiński and Menne (2017), Lemma 3.1. Differentiate
    the tangential projector's idempotence and symmetry
    along the submanifold. The derivative interchanges the
    tangent and perpendicular blocks. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP TraceCyclic InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric
  EuclideanHomOperator EuclideanHomCompositionBound EuclideanGramDifferentialAlgebra EuclideanRectangularAdjoint FiniteCoordinates HomSpaceTopology HomSpaceNormTopology NormFiniteLinearBound
  NormBoundedBilinearUP NormBilinearDifferentialAlgebra NormDifferentialBilinearProduct
  NormDifferentialUP ProductInnerDifferential NormDifferentialSubtraction NormVanishingTangent TangentConeUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ProjectionDerivativeBlocks.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation GN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation XM := (real_norm_metric_space GN).
Local Notation Tan M z := (norm_tangent_cone N M z).
Local Notation comp := (@hom_comp R X X X).

Lemma km_3_1_projector_derivative_idempotence (M U : set X) (F : X->H)
    (x : X) (D : Hom X H) :
  M x -> has_norm_differential N ON U F x D ->
  (forall z, M z -> U z -> comp (F z) (F z)=F z) ->
  forall u, Tan M x u -> comp (D u) (F x)+comp (F x) (D u)=D u.
Proof.
move=> hx hD hIdem u hu.
have hC : bilinear comp := hom_comp_bilinear _ _ _.
have hBound (A B : H) : ON (comp A B)<=1*(ON A*ON B).
  rewrite mul1r.
  exact: euclidean_composition_operator_bound.
have hp := @norm_differential_bilinear_product R X H H H N ON ON ON GN GO GO GO
  comp hC 1 U F F x D D ler01 hBound hD hD.
have h := @norm_differential_subtract R X H N ON GN GO U _ F x _ D hp hD.
have hxC := @subset_closure XM M x hx.
have hz z (hz:M z) (hzU:U z) : comp (F z) (F z)-F z=0.
  by rewrite hIdem // subrr.
have hZ := (@norm_differential_vanishing_tangent R X H N ON GN GO U M _ x _ h hxC hz).2 u hu.
change (comp (D u) (F x)+comp (F x) (D u)-D u=0) in hZ.
by apply/eqP; move/eqP: hZ; rewrite subr_eq0.
Qed.

Lemma km_3_1_projector_derivative_blocks (T L : H) :
  (forall v, T (T v)=T v) -> comp L T+comp T L=L ->
  forall v, T (L (T v))=0 /\ L (v-T v)=T (L (v-T v)).
Proof.
move=> hTT hD v.
have he w : L (T w)+T (L w)=L w.
  exact (congr1 (fun F:H=>F w) hD).
split.
- have h := he (T v).
  rewrite hTT in h.
  have heq := congr1 (fun w : X=>w-L (T v)) h.
  by move: heq; rewrite /= addrAC subrr add0r.
- have h := he (v-T v).
  rewrite (linB (hom_linear T)) hTT subrr (lin0 (hom_linear L)) add0r in h.
  exact: esym h.
Qed.
Lemma km_3_1_projector_derivative_symmetric (M U : set X) (F : X->H)
    (x : X) (D : Hom X H) :
  M x -> has_norm_differential N ON U F x D ->
  (forall z, M z -> U z -> forall v w, P (F z v) w = P v (F z w)) ->
  forall u, Tan M x u -> forall v w, P (D u v) w = P v (D u w).
Proof.
move=> hx hD hSym u hu v w.
pose abs := fun z : R^o=>`|z|.
pose g (A : H) : R^o := P (A v) w-P v (A w).
have hLinear : linear g.
  move=> c A B.
  rewrite /g !hom_addE !hom_scaleE (bilDl (inner_bilinear hP)) (bilDr (inner_bilinear hP))
    (bilZl (inner_bilinear hP)) (bilZr (inner_bilinear hP)).
  change (c*P (A v) w+P (B v) w-(c*P v (A w)+P v (B w))
    = c*(P (A v) w-P v (A w))+(P (B v) w-P v (B w))).
  ring.
pose ev := @HomMap R H R^o g (introT (asboolP _) hLinear).
have [d [f hf]] := @hom_space_finite_basis R X X n (@coordinate_basis R n)
  (@coordinate_basisP R n) n (@coordinate_basis R n) (@coordinate_basisP R n).
have hBound := @norm_finite_linear_bounded R H R^o ON abs GO (@scalar_absolute_value_norm R) d f hf ev.
have h := @norm_differential_postcompose_linear R X H R^o N ON abs GN GO
  (@scalar_absolute_value_norm R) U F x D ev hBound hD.
have hxC := @subset_closure XM M x hx.
have hZero z (hz:M z) (hzU:U z) : ev (F z)=0.
  by change (g (F z)=0); rewrite /g (hSym z hz hzU) subrr.
have hEq := (@norm_differential_vanishing_tangent R X R^o N abs GN (@scalar_absolute_value_norm R)
  U M _ x _ h hxC hZero).2 u hu.
change (P (D u v) w-P v (D u w)=0) in hEq.
by apply/eqP; move/eqP: hEq; rewrite subr_eq0.
Qed.
End ProjectionDerivativeBlocks.
