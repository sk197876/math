(** OpenAI (2026), Theorem 1.1. The two estimates at a point of positive density. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric MetricClosedBalls MetricSubsetBackground MetricDensities
  EuclideanBallVolume MeasureSupport MeasureAlmostUP MeasureAlmostBasic
  MeasureApproximateTangentUP PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalIntegralDensity AllardLocalFirstVariation AllardCompactnessStatement AllardRectifiableVarifolds.
From Menne2010 Require Import ApproximationStatement.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From OpenAI2026aer Require Import TypicalPoints InitialCylinder LocalMassControl.

From Menne2012 Require Import ProjectionPairGeometry.
From OpenAI2026aer Require Import TypicalCylinder InitialInfluence InwardFailedEntries.
From Federer Require Import HilbertFormCompactness InnerConvex HomInner FiniteCoordinates
  NormDifferentialUP NormRegularity EuclideanRectangularAdjoint
  EuclideanSubmanifoldUP CriticalManifoldClassLaws.
From OpenAI2026aer Require Import GluedInitial GluedGraphCoordinates GluedGraphTangent
  TangentTensor MeanField RelativeDerivative FailureTent InwardSignedCentre.
From OpenAI2026aer Require Import RegularityStatement.
From OpenAI2026aer Require Import GluedOutput GluedEstimate GluedPoint TypicalExceptionalSet TypicalRegularity
  ContactInterior SignedStep SignedInduction GluedReduction FitInductive FitFailedEstimate.
From Federer Require Import HausdorffMeasure MeasureUP MeasureBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TypicalFitting.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable U : set (X n).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation initial := (@aer_initial_chart R m l U V).
Local Notation stratum := (@aer_density_stratum R n m U V).
Local Notation regular := (@OpenAI2026aer.RegularityStatement.aer_regular_points R n m U V).
Local Notation typical := (@aer_typical_point R n m U V).
Local Notation J0 := ((2+(m+3))%N%:R:R).
Local Notation kappa := (1/(8*(2* J0+4))).

(** Source for [aer_typical_fitting]: blueprint
    ce:fit, ce:failed, ce:center and in:finish.
    Use the initial chart at the given density. The
    signed estimate at the centre and the estimate on
    failed fits may use different orders of derivatives. *)
Theorem aer_typical_fitting :
    (0 < m)%N -> is_local_integral_varifold V ->
    (forall j k q, (4 <= j)%N -> 0 < k -> (0 < q)%N ->
      (forall d, (0 < d < q)%N -> exists C t0,
        @aer_contact_signed_interior R n m true j d k kappa C t0) ->
      @aer_signed_step R n m true j q k kappa) ->
    (forall (a : X n) (Q : nat) (T : G) p q (frame : mk2_8_2_projections T p q),
      U a -> stratum Q a -> partial_function_graph (@approximate_tangent_plane R n m mu) a T ->
      initial a Q T p q ->
      (exists h, (4 <= h)%N /\ @aer_fit_inductive R m l T p q a U V Q frame h) /\
      @aer_fit_failed_estimate R m l T p q a U V Q frame) ->
    @aer_typical_construction R m l U V.
Proof.
move=> mp integral step build a Q T p q ua density tangent frame first.
have [[h [hp fits]] failed] := build _ _ _ _ _ frame ua density tangent first.
have dim : (0 < m <= n)%N by rewrite mp leq_addr.
have ep : 0 < kappa.
  have jp : 0 < J0 by rewrite ltr0n.
  have pos : 0 < 2* J0+4 := addr_gt0 (mulr_gt0 (ltr0n R 2) jp) (ltr0n R 4).
  exact (divr_gt0 ltr01 (mulr_gt0 (ltr0n R 8) pos)).
exists h; split=> //.
- move=> k kp.
  have order := leq_trans (isT : (2 <= 4)%N) hp.
  exact (@aer_signed_induction_centre R n m h k kappa dim order kp ep
    (fun d dp => step _ _ _ hp kp dp) Q first.1).
apply: (@aer_glued_reduction R m l T p q frame a U V Q h mp hp
  (local_varifold_weight_is_measure integral.1) tangent).
exact (@aer_fit_from_induction R m l T p q a U V Q frame h fits failed).
Qed.
End TypicalFitting.
