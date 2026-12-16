(** OpenAI (2026), Lemma 7.2. The plane of each projected entry. *)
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
From OpenAI2026aer Require Import TypicalPoints FailureTangent.
From Federer Require Import HilbertFormCompactness MeasureRestriction
  MetricDensityZero TangentConeUP MeasureApproximateTangentUP.
From Allard Require Import AllardRectifiableVarifolds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailurePlane.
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

(** Source for [aer_failure_weight_inverse]: blueprint
    eq:ce:limits. The two powers of the similarity
    factors cancel even on a set of infinite mass. *)
Lemma aer_failure_weight_inverse A :
  mu ((@allard_similarity R n c^-1 (- (c *: a))) @` A) =
    (((c^-1)^+m)%:E* nu A)%E.
Proof.
have eqn : @allard_similarity R n c^-1 (- (c *: a)) = g.
  by apply: funext=> y; exact (@allard_similarity_inverseE R n c a cp y).
have back : f @` (g @` A) = A.
  apply/seteqP; split=> y.
  - by move=> [_ [z az <-] <-]; rewrite (allard_similarity_inverseK a cp).
  by move=> ay; exists (g y); [exists y|rewrite (allard_similarity_inverseK a cp)].
have sc := scaling (g @` A).
rewrite back in sc.
by rewrite eqn sc muleA -EFinM -exprMn mulVf ?(gt_eqF cp) // expr1n mul1e.
Qed.

(** Source for [aer_failure_plane]: blueprint ce:failed.
    The approximate tangent plane is unchanged at
    every point at which it exists. *)
Theorem aer_failure_plane (x : X) Q :
  partial_function_graph (plane nu) (f x) Q <->
  partial_function_graph (plane mu) x Q.
Proof.
have back := @aer_failure_tangent_image R n m c^-1 (- (c *: a))
  (ltac:(by rewrite invr_gt0)) nu mu mn mm aer_failure_weight_inverse (f x).
rewrite (@allard_similarity_inverseE R n c a cp) (allard_similarityK a cp) in back.
have same : tangent nu m (f x) = tangent mu m x.
  apply/seteqP; split=> //.
  exact (@aer_failure_tangent_image R n m c a cp mu nu mm mn scaling x).
by rewrite !approximate_tangent_planeE same.
Qed.
End FailurePlane.
