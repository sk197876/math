(** OpenAI (2026), Lemma 7.2. The nearest point tube in the original coordinates. *)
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
From OpenAI2026aer Require Import BaseDilation NearestTube FailureManifold FailureForm FailureNearest.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureTube.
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

Variables (D : set X) (k : R).
Hypothesis tube : @aer_nearest_tube R n m S D k.

(** Source for [aer_failure_tube]: blueprint eq:ce:physicalparameters.
    The second fundamental form and the displacement acquire
    reciprocal factors. Their product in the thinness condition
    is unchanged. *)
Theorem aer_failure_tube :
    @aer_nearest_tube R n m S0 (f @^-1` D) (c* k).
Proof.
have proj x (dx : (f @^-1` D) x) :=
  @aer_failure_projection R n c a cp S x (aer_tube_unique tube dx).
constructor.
- exact (@aer_failure_manifold R n m c a cp S 2 (aer_tube_manifold tube)).
- exact (mulr_ge0 (ltW cp) (aer_tube_curvature tube)).
- move=> x sx b form; exact (@aer_failure_curvature R n m c a cp S D k tube x b sx form).
- rewrite openE=> x dx.
  exact (@allard_similarity_continuous R n c a cp x D
    (open_nbhs_nbhs (conj (aer_tube_open tube) dx))).
- by move=> x dx; exact (proj x dx).1.
- move=> x dx; change (S (f (point C0 x))).
  by rewrite (proj x dx).2; exact (aer_tube_range tube dx).
move=> x dx.
have le := aer_tube_thin tube dx.
rewrite -(proj x dx).2 allard_similarityB inner_normZ (gtr0_norm cp) in le.
by rewrite [c* k]mulrC !mulrA; rewrite !mulrA in le.
Qed.
End FailureTube.
