(** MK2, Remark 5.2. The whole original graph is a submanifold,
    and its tangent is the range of the differential of its section. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormRegularity
  NormDifferentialUP NormFiniteLinearBound FiniteCoordinates FiniteNormLinearRangeClosed
  NormLinearIsometryInverse NormSectionShearUP NormSectionShear EuclideanSubmanifoldUP
  DiffeomorphismPlaneSection SectionTangentImage TangentConeUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegraphSectionChart.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation hNY := (inner_norm_real_norm hB).

Lemma mk2_graph_section_tangent (f : Y -> X) (p : Hom X Y) (D : Hom Y X) x :
  cancel f p -> has_norm_differential NY N setT f x D ->
  norm_tangent_cone N (f @` setT) (f x) = range D.
Proof.
move=> hP0 hD.
have hp := @norm_finite_linear_bounded R X Y N NY hN hNY n _ (@coordinate_basisP R n) p.
have hClosed := @finite_norm_linear_range_closed R Y X N hN n _ (@coordinate_basisP R n) D.
exact: (@norm_section_tangent_image R Y X NY N hNY hN setT f x D p hD hp
  (fun y _=>hP0 y) hClosed).
Qed.

Lemma mk2_graph_section_submanifold (f : Y -> X) (p : Hom X Y) (j : Hom Y X) k :
  cancel j p -> cancel f p -> (forall y, N (j y) = NY y) -> norm_class hNY hN setT f k ->
  @is_euclidean_submanifold R n m k (f @` setT).
Proof.
move=> hjp hfp hJ hf z hz.
have hp := @norm_finite_linear_bounded R X Y N NY hN hNY n _ (@coordinate_basisP R n) p.
have hj := @norm_linear_isometry_bounded R Y X NY N j hJ.
pose S := @norm_section_shear R X Y p j f.
pose T := @norm_section_shear_inverse R X Y p j f.
pose M := f @` setT.
have hD := @norm_section_shear_diffeomorphism R X Y N NY hN hNY p j hp hj hjp
  setT f k hf (fun y _=>hfp y).
have hS y : S (f y) = j y by rewrite /S /norm_section_shear hfp addrAC subrr add0r.
have hImage : S @` M = j @` setT.
  apply/seteqP; split=> y.
  - move=> [a [x _ <-] <-]; exists x; first exact I.
    by rewrite hS.
  - move=> [x _ <-]; exists (f x); first by exists x.
    exact: hS.
have hOpen : @relatively_open_set [the topologicalType of real_norm_metric_space hN] M M.
  exists setT; split; first exact: openT.
  by rewrite setIT.
exact: (@diffeomorphism_plane_section R n m k M M setT (hom_as_linear p) (hom_as_linear j)
  S T z hjp hD (fun _ _=>Logic.I) hImage hOpen hz).
Qed.
End RegraphSectionChart.
