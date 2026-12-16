(** OpenAI (2026), Proposition 7.4. The distance of one of two entries from the comparison graph *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  TangentConeUP MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardProjectionContinuity AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightCurvatureSecondForm.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral.

From Federer Require Import TensorUP HomNormBound InnerCauchy InnerNormInequalities
  HomInnerCoordinates.
From Allard Require Import AllardOrthogonalProjectors AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From MK2 Require Import HeightNearestIdentity.
From OpenAI2026aer Require Import TiltBlock TiltSpectrum ShapeTrace NormalTrace
  ReferenceWeight InwardCutCost.
From Federer Require Import Bilinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardFibreDistance.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation T := (R_n R m).
Local Notation Y := (inner_metric_space hA).
Local Notation NT := (inner_norm hA).
Local Notation G := (projection_grassmann R n m).
Local Notation basis := (@coordinate_basisP R n).
Local Notation P Q := (set_val (Q : G) : Hom E E).
Local Notation hs := (hom_inner_productP hB hB basis).
Local Notation HS := (hom_norm hB hB basis).
Local Notation p S := (@federer1959_nearest_point R n (closure S)).


(** Source for [aer_inward_small_tilt]: blueprint ce:weights,
    between eq:ce:witness and eq:ce:payingweights. We may choose
    the tilt threshold in Lemma 7.2 before the failure scale. *)
Lemma aer_inward_small_tilt (A Q : G) :
  aer_tilt A Q <= 1/32 -> HS (P A-P Q) <= 1/4.
Proof.
rewrite aer_tilt_distance expr2; nra.
Qed.

(** Source for [aer_inward_tilt_transfer]: blueprint ce:weights,
    before eq:ce:payingweights. Compare first to the tangent
    plane at the centre, then to that of the failed fit. *)
Lemma aer_inward_tilt_transfer (A B0 C D : G) :
  aer_tilt A B0 <= 1/32 -> aer_tilt B0 C <= 1/32 -> aer_tilt C D <= 1/32 ->
  aer_tilt A D <= 1/2.
Proof.
move=> /aer_inward_small_tilt ab /aer_inward_small_tilt bc /aer_inward_small_tilt cd.
have tri (a b c : G) : HS (P a-P c) <= HS (P a-P b)+HS (P b-P c).
  have le := inner_norm_triangle hs (P a-P b) (P b-P c).
  by rewrite addrA subrK in le.
have high : HS (P A-P D) <= 1.
  by move: (tri A B0 C) (tri A C D); lra.
have low : 0 <= HS (P A-P D) := inner_norm_nonnegative hs _.
rewrite aer_tilt_distance; apply: ler_wpM2r; first by rewrite invr_ge0.
by rewrite expr2; exact (le_trans (ler_piMr low high) high).
Qed.

Variable H0 : G.
Variable horizontal : X -> Y.
Hypothesis proj : forall x y, NT (horizontal x-horizontal y) = N (P H0 (x-y)).

(** Source for [aer_inward_fibre_projection]: blueprint ce:weights,
    before eq:ce:payingweights. The difference of the two entries
    is orthogonal to the failed fit at their common footpoint. *)
Lemma aer_inward_fibre_projection (F D : set X) (k : R)
    (tube : @aer_nearest_tube R n m F D k) (x y : X)
    (dx : D x) (dy : D y) :
  p F x = p F y ->
  aer_tilt H0 (aer_tangent_plane (aer_tube_manifold tube) (aer_tube_range tube dx))
    <= 1/32 ->
  NT (horizontal x-horizontal y) <= N (x-y)/4.
Proof.
move=> same /aer_inward_small_tilt small.
pose Q := aer_tangent_plane (aer_tube_manifold tube) (aer_tube_range tube dx).
have nil (z : X) (dz : D z) (eq : p F z = p F x) : P Q (z-p F x) = 0.
  have normal := aer_tube_normal tube dz.
  rewrite eq in normal.
  exact (mk2_height_normal_in_projector_kernel (aer_tube_manifold tube)
    (aer_tube_range tube dx) normal).
have zero : P Q (x-y) = 0.
  have id0 : x-y = x-p F x-(y-p F x) by rewrite opprB addrA subrK.
  by rewrite id0 (linB (hom_linear _)) (nil x dx erefl) (nil y dy (esym same)) subrr.
have bound := @hom_norm_vector_bound R E E B B hB hB n _ basis (P H0-P Q) (x-y).
rewrite (linB (hom_eval_linear _)) zero subr0 in bound.
rewrite proj; apply: (le_trans bound).
by rewrite [in leRHS]mulrC -[in leRHS](mul1r 4^-1); exact (ler_wpM2r
  (inner_norm_nonnegative hB _) small).
Qed.

Variables (S U : set X) (k : R) (tube : @aer_nearest_tube R n m S U k).
Hypotheses (chart : forall x y, S x -> S y ->
  N (x-y) <= 2*NT (horizontal x-horizontal y))
  (lip : forall x y, NT (horizontal x-horizontal y) <= N (x-y)).

(** Source for [aer_inward_fibre_distance]: blueprint ce:weights,
    before eq:ce:payingweights. The triangle inequality gives
    a lower bound for one of the distances without choosing an
    intersection of the normal fibre with the comparison graph. *)
Lemma aer_inward_fibre_distance (x y : X) :
  U x -> U y ->
  NT (horizontal x-horizontal y) <= N (x-y)/4 ->
  N (x-y)/12 <= N (x-p S x) \/ N (x-y)/12 <= N (y-p S y).
Proof.
move=> ux uy gap.
have tri (a b c : E) : N (a-c) <= N (a-b)+N (b-c).
  by have h := inner_norm_triangle hB (a-b) (b-c); rewrite addrA subrK in h.
have tri0 (a b c : X) : NT (horizontal a-horizontal c) <=
    NT (horizontal a-horizontal b)+NT (horizontal b-horizontal c).
  by have h := inner_norm_triangle hA (horizontal a-horizontal b) (horizontal b-horizontal c);
    rewrite addrA subrK in h.
have np (a b : E) : N (a-b) = N (b-a) by rewrite -opprB inner_normN.
have nearx := lip (p S x) x; rewrite np in nearx.
have neary := lip y (p S y).
have bound := @chart _ _ (aer_tube_range tube ux) (aer_tube_range tube uy).
have high : N (x-y) <= 6*(N (x-p S x) + N (y-p S y)).
  have ext := tri (p S x) (p S y) y; rewrite [N (p S y-y)]np in ext.
  by move: (tri x (p S x) y) (tri0 (p S x) x y) (tri0 (p S x) y (p S y)); lra.
case: (lerP (N (x-y)/12) (N (x-p S x)))=> le; first by left.
by right; lra.
Qed.
End InwardFibreDistance.
