(** OpenAI (2026), Lemma 7.2. Approximate tangent planes under a similarity. *)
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
From OpenAI2026aer Require Import TypicalPoints.
From Federer Require Import HilbertFormCompactness MeasureRestriction
  MetricDensityZero TangentConeUP MeasureApproximateTangentUP.
From Allard Require Import AllardRectifiableVarifolds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureTangent.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space ip).
Local Notation N := (inner_norm ip).
Local Notation G := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation L U := (@metric_subset R G (pi @^-1` U)).
Variables (c : R) (a : E).
Hypothesis cp : 0 < c.
Local Notation f := (@allard_similarity R n c a).
Local Notation g := (@allard_similarity_inverse R n c a).
Variables (mu nu : set X -> \bar R).
Hypotheses (mm : is_measure mu) (mn : is_measure nu)
  (scaling : forall A, nu (f @` A) = ((c^+m)%:E* mu A)%E).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation tangent := (@measure_approximate_tangent_cone R E N hN).
Local Notation plane := (@approximate_tangent_plane R n m).

(** Source for [aer_failure_tangent_image]: blueprint
    eq:ce:physicalparameters. Apply the zero density
    argument of AllardLocalVarifoldSimilarity to the
    two weight measures in place of restrictions of
    Hausdorff measure. *)
Lemma aer_failure_tangent_image x :
  tangent mu m x `<=` tangent nu m (f x).
Proof.
move=> v hv B zero.
have mr := measure_restrict_is_measure mm (~` (f @^-1` B)).
have nr := measure_restrict_is_measure mn (~` B).
have cut (A : set E) :
    measure_restrict nu (~` B) (f @` A) =
      ((c^+m)%:E* measure_restrict mu (~` (f @^-1` B)) A)%E.
  rewrite /measure_restrict -scaling; congr nu.
  rewrite !(allard_similarity_image a cp).
  by apply/seteqP; split=> y /=; rewrite /preimage /= (allard_similarity_inverseK a cp).
have small := @allard_similarity_zero_density R n m c a cp _ _ x mr nr cut zero.
move=> e ep.
pose d := Num.min e (e/c).
have dp : 0 < d by rewrite lt_min ep divr_gt0.
have de : d <= e by rewrite ge_min lexx.
have dc : d <= e/c by rewrite ge_min lexx orbT.
have [y [t [by0 [tp [near close]]]]] := hv (f @^-1` B) small d dp.
exists (f y),(t/c); split=> //.
split; first by rewrite divr_gt0.
rewrite allard_similarityB inner_normZ gtr0_norm // scalerA divfK ?gt_eqF //.
split; last exact (lt_le_trans close de).
rewrite -ltr_pdivlMl // mulrC.
exact (lt_le_trans near dc).
Qed.
End FailureTangent.
