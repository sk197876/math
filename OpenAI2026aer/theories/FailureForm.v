(** OpenAI (2026), Lemma 7.2. The second fundamental form at the two scales. *)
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
From Allard Require Import AllardFiniteSecondFundamentalForm AllardHomInnerProduct.
From MK2 Require Import ShapeOperatorContraction.
From OpenAI2026aer Require Import BaseDilation NearestTube FailureManifold FailureCone.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureForm.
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

Local Notation sf := (@mk2_second_fundamental_form_norm R n).

(** Source for [aer_failure_form]: blueprint eq:ce:physicalparameters.
    Pull a test normal field back to the original surface and
    differentiate it there. The tangent vectors do not change. *)
Lemma aer_failure_form x b :
  @is_local_second_fundamental_form R n S0 x b ->
  @is_local_second_fundamental_form R n S (f x) (fun v w => c^-1 *: b v w).
Proof.
move=> [sym lin nor diff].
have same y := aer_failure_cone a cp S y.
rewrite /is_local_second_fundamental_form -(same x); split.
- by move=> v w tv tw; rewrite sym.
- move=> d v u w tv tu tw.
  by rewrite lin // scalerDr !scalerA mulrC.
- by move=> v w u tv tw tu; rewrite (inner_scaler ip) nor // mulr0.
move=> W G L v w orth dG tv tw.
have dx : has_norm_differential N N (f @^-1` W) (fun y => G (f y)) x (c*:L).
  rewrite aer_failure_affine; rewrite aer_failure_affine in dG.
  exact (aer_base_preimage_differential GN GN dG).
have test y u (sy : S0 y) (wy : (f @^-1` W) y) (tu : Tan S0 y u) :
    B u (G (f y)) = 0.
  rewrite (same y) in tu.
  exact (orth (f y) u sy wy tu).
have eq := diff (f @^-1` W) (fun y => G (f y)) (c*:L) v w test dx tv tw.
rewrite hom_scaleE (inner_scaler ip) in eq.
by rewrite (inner_scalel ip) -mulrN -eq mulrA mulVf ?gt_eqF // mul1r.
Qed.

(** Source for [aer_failure_curvature]: blueprint eq:ce:physicalparameters.
    A bound k for the rescaled form gives the bound c k on
    the original centre. *)
Lemma aer_failure_curvature D k (tube : @aer_nearest_tube R n m S D k) x b :
  S0 x -> @is_local_second_fundamental_form R n S0 x b ->
  (sf (Tan S0 x) b <= (c* k)%:E)%E.
Proof.
move=> sx form.
have cap := aer_tube_form tube sx (aer_failure_form form).
rewrite (aer_failure_cone a cp S x).
apply: ge_ereal_sup=> _ [->|[u [v [tu [tv [nu [nv ->]]]]]]].
  by rewrite lee_fin; exact (mulr_ge0 (ltW cp) (aer_tube_curvature tube)).
have le : ((N (c^-1*:b u v))%:E <= k%:E)%E.
  apply: le_trans _ cap; apply: ereal_sup_ubound.
  by right; exists u,v.
by move: le; rewrite !lee_fin inner_normZ gtr0_norm ?invr_gt0 // mulrC
  ler_pdivrMr // [k* c]mulrC.
Qed.
End FailureForm.
