(** OpenAI (2026), Lemma 7.2. Straightening the centre in the original coordinates. *)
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

Section FailureManifold.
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

Local Notation h := (@aer_base_dilation R E (-(c*:a)) c).
Local Notation i := (@aer_base_inverse R E (-(c*:a)) c).

(** Source for [aer_failure_affine]: blueprint eq:ce:physicalparameters.
    Write the ambient similarity as a change of parameters. *)
Lemma aer_failure_affine : f = h.
Proof. by apply: funext=> x; rewrite /allard_similarity scalerBr. Qed.

(** Source for [aer_failure_manifold]: blueprint eq:ce:physicalparameters.
    Compose a straightening with the similarity. The target plane
    and the image of the straightening stay the same. *)
Lemma aer_failure_manifold k :
  @is_euclidean_submanifold R n m k S ->
  @is_euclidean_submanifold R n m k S0.
Proof.
rewrite aer_failure_affine => man x sx.
have [A [D [s [t [Z [ix dif image]]]]]] := man (h x) sx.
have [eq cf cg sf sg lf lg] := dif.
have c1 := @aer_base_preimage_class R E E N N GN GN (-(c*:a)) c A s k cf.
have c2 := @aer_base_inverse_class R E E N N GN GN (-(c*:a)) c D t k cg.
exists (h @^-1` A),D,(fun z => s (h z)),(fun z => i (t z)),Z; constructor.
- exact (norm_class_continuous c1 (norm_domain_interior_member GN ix)).1.
- constructor=> //.
  + by move=> y ay; apply: sf.
  + by move=> y dy; rewrite /preimage /= (aer_base_inverseK (-(c*:a)) cp); apply: sg.
  + by move=> y ay; rewrite lf // (aer_base_dilationK (-(c*:a)) cp).
  by move=> y dy; rewrite (aer_base_inverseK (-(c*:a)) cp); apply: lg.
rewrite -image; apply/seteqP; split.
- by move=> _ [y [sy ay] <-]; exists (h y).
move=> _ [y [sy ay] <-]; exists (i y).
- by rewrite /preimage /= (aer_base_inverseK (-(c*:a)) cp).
by rewrite (aer_base_inverseK (-(c*:a)) cp).
Qed.
End FailureManifold.
