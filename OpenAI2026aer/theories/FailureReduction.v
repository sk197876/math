(** OpenAI (2026), Lemma 7.2. The order of choices for all failed fits. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP HilbertFormCompactness.
From OpenAI2026aer Require Import DescentScale FailureTent.
From Federer Require Import TensorUP Hom Bilinear CoveringFamilyUP
  MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From OpenAI2026aer Require Import InitialCylinder.
From Federer Require Import MetricDensities MeasureApproximateTangentUP PartialFunctionUP
  LipschitzUP TangentConeUP EuclideanBallVolume MetricClosedBalls.
From Allard Require Import AllardLocalFirstVariation.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TiltBlock NearestTube ShapeTrace InwardFailedEntries
  FailureSimilarity FailurePlane FailureDensity FailureCylinder.
From OpenAI2026aer Require Import TypicalPoints RealIntegrals FailureNormalized FailureScale FailureReturn FitFailedEstimate.
From Allard Require Import AllardLocalVarifoldSimilarity AllardLocalIntegralDensity.
From Federer Require Import MeasureScaleIntegral MeasurePushforward SummableRealArithmetic.
From OpenAI2026aer Require Import GluedMinimal GluedJet GluedInitial.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureReduction.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (a : X n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Variable Q : nat.
Variable frame : mk2_8_2_projections T p q.
Local Notation normed := (@aer_failure_normalized R m l T p q Q frame).
Local Notation goal := (@aer_fit_failed_estimate R m l T p q a U V Q frame).
Local Notation stationary := (@allard_local_total_first_variation R n m U V U = 0%E).

(** Source for [aer_failure_reduction]: blueprint ce:failed,
    eq:ce:physicalparameters. Fix the charge before the choice
    of original scale. For each tolerance the same change of
    scale works at every subsequent fitting radius. *)
Theorem aer_failure_reduction J0 :
    open U -> is_local_integral_varifold V -> stationary ->
    (forall J j k C0, (J0 <= J)%N -> (6 <= J)%N -> (J+4 < j)%N ->
      (m+4 <= j)%N -> 0 < C0 ->
      exists u a0 b0 h D, [ /\ 0 < u, 0 < a0 <= 1, 0 < b0, 0 < h &
        0 < D /\ normed J j k C0 u a0 b0 h D ]) ->
    goal.
Proof.
move=> ou iv stat estimates.
exists J0=> J j k C0 J0J order jj mj cp.
have [u [a0 [b0 [h [D [up an bp hp [dp solve]]]]]]] :=
  estimates J j k C0 J0J order jj mj cp.
exists (u^+J); split; first exact (exprn_gt0 J up).
move=> M small.
have jp := leq_trans (isT : (1 <= 6)%N) order.
have [t [/andP[tp tu] eqn]] := @aer_failure_root R J M u jp small up.
exists h,1; split=> // r s rs /andP[sp _] initial.
pose c := t/s.
have pos : 0 < c := divr_gt0 tp sp.
have ct : c* s = t by rewrite /c divfK ?gt_eqF.
have bound : 0 < c* s <= u by rewrite ct tp.
have norm : M = (c* s)^+J by rewrite ct eqn.
exists a0,(b0* c^+j/c),D; split=> //.
- exact (divr_gt0 (mulr_gt0 bp (exprn_gt0 j pos)) pos).
move=> ell y f.
exact (@aer_failure_return R m l T p q a U V Q j r a0 b0 h M c pos frame
  J k C0 D u s ell y f ou iv stat solve rs bound norm initial).
Qed.
End FailureReduction.
