(** OpenAI (2026), Lemma 7.2. Preservation of multiplicity. *)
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
From Federer Require Import EuclideanBallVolume PositiveRadiusLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureDensity.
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
Local Notation ball := (@metric_closed_ball R X).
Local Notation density := (@metric_ball_density R X m).

(** Source for [aer_failure_ball_density]: blueprint
    eq:ce:physicalparameters. Closed balls correspond
    at the two scales. *)
Lemma aer_failure_ball_density (x : X) r : 0 < r ->
    density nu (f x) (c* r) = density mu x r.
Proof.
move=> rp.
have same : ball (f x) (c* r) = f @` ball x r.
  rewrite (allard_similarity_image a cp); apply/seteqP; split=> y;
    rewrite /metric_closed_ball /=; have := @allard_similarity_distance R n c a cp x (g y);
    rewrite (allard_similarity_inverseK a cp)=> ->; by rewrite ler_pM2l.
rewrite /metric_ball_density same scaling exprMn.
have ap := (euclidean_unit_ball_volumeE R m).2.
have hp := exprn_gt0 m cp.
have ep := exprn_gt0 m rp.
rewrite !inver !gt_eqF ?mulr_gt0 // -muleA muleCA -EFinM.
congr (_ * _%:E)%E.
by rewrite mulrCA invfM mulrA mulfV ?gt_eqF ?mul1r.
Qed.

(** Source for [aer_failure_density]: blueprint ce:failed.
    The two density quotients have the same set of
    values on corresponding intervals. This also covers
    points where a common density does not exist. *)
Theorem aer_failure_density (x : X) (q : \bar R) :
    partial_function_graph (metric_density m nu) (f x) q <->
    partial_function_graph (metric_density m mu) x q.
Proof.
have eqn (b : R) :
    positive_radius_values (density nu (f x)) (c* b) =
    positive_radius_values (density mu x) b.
  apply/seteqP; split=> u [r [/andP[rp rb] ->]].
  - have pos := divr_gt0 rp cp.
    exists (r/c); split; first by rewrite pos /= ltr_pdivrMr // mulrC.
    by rewrite -(aer_failure_ball_density x pos) [c*(r/c)]mulrC divfK ?gt_eqF.
  exists (c* r); split; first by rewrite mulr_gt0 // ltr_pM2l.
  exact (esym (aer_failure_ball_density x rp)).
have levels (h : set (\bar R) -> \bar R) :
    [set a | exists b, 0 < b /\ a = h (positive_radius_values (density nu (f x)) b)] =
    [set a | exists b, 0 < b /\ a = h (positive_radius_values (density mu x) b)].
  apply/seteqP; split=> u [b [bp ->]].
  - exists (b/c); split; first by rewrite divr_gt0.
    by rewrite -eqn [c*(b/c)]mulrC divfK ?gt_eqF.
  by exists (c* b); split; [rewrite mulr_gt0|rewrite eqn].
by rewrite !metric_density_graph /upper_metric_density /lower_metric_density
  /positive_radius_upper_limit /positive_radius_lower_limit !levels.
Qed.
End FailureDensity.
