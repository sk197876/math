(** OpenAI (2026), Lemma 7.2. Tangent cones under a change of scale. *)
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
From Federer1959 Require Import NearestPointDisplacements NearestPointNormal.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import ShapeOperatorContraction.
From OpenAI2026aer Require Import BaseDilation NearestTube.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureCone.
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

(** Source for [aer_failure_cone]: blueprint eq:ce:physicalparameters.
    In both directions one can compensate for the change in
    the length of a secant by changing its scalar multiplier. *)
Lemma aer_failure_cone x : Tan S0 x = Tan S (f x).
Proof.
apply/seteqP; split=> v hv e ep.
- have dp : 0 < Num.min e (e/c) by rewrite lt_min ep divr_gt0.
  have [y [r [sy [rp [small near]]]]] := hv _ dp.
  exists (f y), (r/c); split=> //; split; first exact (divr_gt0 rp cp).
  move: small; rewrite lt_min => /andP[_ small].
  split.
  + by rewrite allard_similarityB inner_normZ (gtr0_norm cp) -ltr_pdivlMl // mulrC.
  by rewrite allard_similarityB scalerA divfK ?gt_eqF //; move: near; rewrite lt_min => /andP[].
have dp : 0 < Num.min e (e*c) by rewrite lt_min ep mulr_gt0.
have [y [r [sy [rp [small near]]]]] := hv _ dp.
exists (g y), (r* c); split; first by rewrite /preimage /= (allard_similarity_inverseK a cp).
split; first exact (mulr_gt0 rp cp).
have eq : y-f x = c*: (g y-x).
  by rewrite -(@allard_similarityB R n c a) (allard_similarity_inverseK a cp).
move: small; rewrite lt_min eq inner_normZ (gtr0_norm cp) => /andP[_ small].
split; first by move: small; rewrite mulrC (ltr_pM2r cp).
by move: near; rewrite eq scalerA lt_min => /andP[].
Qed.
End FailureCone.
