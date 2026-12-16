(** OpenAI (2026), Lemma 7.2. The nearest point in the original coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric InnerNormTopologyAdapters
  MetricSubsetBackground MetricClosedBalls MeasureSupport MeasureUP MeasureBasic
  MeasurePushforward MeasureScaleIntegral MeasureAlmostUP MeasureAlmostBasic
  HausdorffMeasure PartialFunctionUP MetricDensities.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalVarifolds
  AllardLocalVarifoldOpenRestriction AllardLocalIntegralDensity
  AllardLocalVarifoldSimilarity.
From Federer Require Import Hom NormDifferentialUP NormRegularity NormDiffeomorphismUP
  EuclideanSubmanifoldUP TangentConeUP InnerNearestUP InnerNormInequalities
  HilbertFormCompactness InnerProductUP InnerProductLaws Bilinear.
From Federer1959 Require Import NearestPointDisplacements NearestPointNormal NearestPointContinuity.
From Federer Require Import HomeomorphicImageClosure.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import ShapeOperatorContraction.
From OpenAI2026aer Require Import BaseDilation NearestTube.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureNearest.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space ip).
Local Notation N := (inner_norm ip).
Local Notation GN := (inner_norm_real_norm ip).
Local Notation B := (@euclidean_inner_product R n).
Local Notation Tan := (norm_tangent_cone N).
Variables (c : R) (a : E).
Hypothesis cp : 0 < c.
Local Notation f := (@allard_similarity R n c a).
Local Notation g := (@allard_similarity_inverse R n c a).
Variable S : set X.
Local Notation S0 := (f @^-1` S).
Local Notation C := (@closure X S).
Local Notation C0 := (@closure X S0).
Local Notation point := (@federer1959_nearest_point R n).
Local Notation unp := (@federer1959_unp R n).
Local Notation near := (@is_inner_nearest R E B ip).

(** Source for [aer_failure_closure]: blueprint eq:ce:physicalparameters.
    Transport the closure as well as the open part of the centre. *)
Lemma aer_failure_closure : C0 = f @^-1` C.
Proof.
have eq := @homeomorphic_image_closure X X g f S
  (allard_similarity_inverseK a cp) (allard_similarityK a cp)
  (@allard_similarity_inverse_continuous R n c a cp)
  (@allard_similarity_continuous R n c a cp).
by rewrite !(allard_similarity_inverse_image a cp) in eq.
Qed.

(** Source for [aer_failure_nearest]: blueprint eq:ce:physicalparameters.
    A positive similarity preserves minimisers of the distance. *)
Lemma aer_failure_nearest x y : near x C0 y <-> near (f x) C (f y).
Proof.
rewrite aer_failure_closure.
have eq z : N (f x-f z) = c* N (x-z).
  by rewrite allard_similarityB inner_normZ (gtr0_norm cp).
split=> [[sy best]|[sy best]]; constructor=> // z sz.
- have ez : f (g z) = z := allard_similarity_inverseK a cp z.
  have sub : C (f (g z)) by rewrite ez.
  by rewrite -[in leRHS]ez !eq (ler_pM2l cp); exact (best _ sub).
by have := best (f z) sz; rewrite !eq (ler_pM2l cp).
Qed.

(** Source for [aer_failure_projection]: blueprint eq:ce:physicalparameters.
    Uniqueness gives the identity for the two projections. *)
Lemma aer_failure_projection x : unp C (f x) ->
  unp C0 x /\ f (point C0 x) = point C (f x).
Proof.
move=> ux.
have [closest only] := federer1959_nearest_point_specification ux.
have u0 : unp C0 x.
  exists (g (point C (f x))); split.
  - by apply/aer_failure_nearest; rewrite (allard_similarity_inverseK a cp).
  move=> y ny.
  by rewrite -[LHS](allard_similarityK a cp y) (only _ ((aer_failure_nearest x y).1 ny)).
split=> //; apply: only.
exact ((aer_failure_nearest _ _).1 (federer1959_nearest_point_specification u0).1).
Qed.
End FailureNearest.
