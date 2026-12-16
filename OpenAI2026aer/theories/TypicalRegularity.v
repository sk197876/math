(** OpenAI (2026), Theorem 1.1. Regularity outside the exceptional set. *)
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
From OpenAI2026aer Require Import GluedOutput GluedEstimate GluedPoint TypicalExceptionalSet.
From Federer Require Import HausdorffMeasure MeasureUP MeasureBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TypicalChart.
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

Local Notation singular := (@OpenAI2026aer.RegularityStatement.aer_singular_points R n m U V).
Local Notation H := (@hausdorff_measure R (X n) m).

(** Source for [aer_typical_construction]: blueprint
    ce:new-typical and in:finish. The order of the
    comparison surface may depend on the point and
    its multiplicity. *)
Definition aer_typical_construction :=
  forall (a : X n) (Q : nat) (T : G) p q,
    U a -> stratum Q a -> partial_function_graph (@approximate_tangent_plane R n m mu) a T ->
    mk2_8_2_projections T p q -> initial a Q T p q ->
    exists h : nat, [ /\ (4 <= h)%N,
      (forall k, 0 < k -> exists C t,
        @aer_inward_signed_centre R n m h Q k kappa C t) &
      @aer_glued_construction R m l T p q a U V Q h ].

(** Source for [aer_typical_singular_null]: blueprint
    thm:main. The exceptional set already has zero
    Hausdorff measure. On its complement the graph
    estimates imply regularity point by point. *)
Theorem aer_typical_singular_null :
  (0 < m)%N -> open U -> is_local_integral_varifold V -> variation U = 0%E ->
  aer_typical_construction -> H singular = 0%E.
Proof.
move=> mp ou integral stationary build.
have dim : (0 < m <= n)%N by rewrite mp leq_addr.
have [_ narrow] := @aer_singular_measure_on_typical_points R n m U V dim ou integral stationary.
have empty : singular `&` typical = set0.
  apply/seteqP; split=> [a [[_ bad] good]|a []].
  exact (bad (@aer_glued_point R m l U V mp ou integral stationary a good (build a))).
by rewrite narrow empty (measure_empty (@hausdorff_measure_is_measure R (X n) m)).
Qed.
End TypicalChart.

Section TypicalRegularity.
(** Source for [aer_typical_reduction]: blueprint
    thm:main. Pass from the decomposition of the
    ambient dimension as m+l to arbitrary m<n. *)
Theorem aer_typical_reduction :
  (forall (R : realType) (m l : nat)
    (U : set (inner_metric_space (@euclidean_inner_productP R (m+l)%N)))
    (V : set (@metric_subset R (grassmann_bundle R (m+l)%N m)
      ((@grassmann_bundle_point R (m+l)%N m) @^-1` U)) -> \bar R),
    (0 < m)%N -> (0 < l)%N -> open U -> is_local_integral_varifold V ->
    @allard_local_total_first_variation R (m+l)%N m U V U = 0%E ->
    @aer_typical_construction R m l U V) ->
  OpenAI2026aer.RegularityStatement.aer_theorem_1_1_statement.
Proof.
move=> build R n m U V /andP[mp strict].
have lp : (0 < n-m)%N by rewrite subn_gt0.
move: U V; rewrite -[n](subnKC (ltnW strict))=> U V ou integral stationary.
exact (@aer_typical_singular_null R m (n-m)%N U V mp ou integral stationary
  (build R m (n-m)%N U V mp lp ou integral stationary)).
Qed.
End TypicalRegularity.
