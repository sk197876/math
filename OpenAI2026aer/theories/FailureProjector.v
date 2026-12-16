(** OpenAI (2026), Lemma 7.2. The tangent projector in the original coordinates. *)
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
From OpenAI2026aer Require Import BaseDilation NearestTube FailureCone ShapeTrace.
From Allard Require Import AllardFiniteTangentProjector.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureProjector.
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

(** Source for [aer_failure_projector]: blueprint eq:ce:physicalparameters.
    Equality of the tangent cones determines the two points
    of the Grassmannian, including at the projected point. *)
Lemma aer_failure_projector x y
    (man0 : @is_euclidean_submanifold R n m 2 S0)
    (man : @is_euclidean_submanifold R n m 2 S)
    (sx : S0 x) (sy : S y) :
    f x = y -> aer_tangent_plane man0 sx = aer_tangent_plane man sy.
Proof.
move=> eq; apply: val_inj.
change (set_val (aer_tangent_plane man0 sx) = set_val (aer_tangent_plane man sy)).
rewrite !aer_tangent_planeE.
have [my [Z [tz pr]]] :=
  @allard_finite_tangent_projector_specification R n m S 2 y isT man sy.
apply: (allard_finite_tangent_projector_unique
  (@allard_finite_tangent_projector_specification R n m S0 2 x isT man0 sx)).
have tz0 := trans_eq (aer_failure_cone a cp S x)
  (trans_eq (congr1 (Tan S) eq) tz).
exact (conj sx (ex_intro _ Z (conj tz0 pr))).
Qed.
End FailureProjector.
