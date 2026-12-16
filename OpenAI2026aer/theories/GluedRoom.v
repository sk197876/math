(** OpenAI (2026), Proposition 7.3. Localisation near the centre and the tangent plane *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative NearestTube
  ProjectionMass ReferenceWeight SelectionChart BaseDistance InwardChartRadius
  ChartCoordinates InwardDistance InwardDistancePatch InwardDistanceBounds.
From Federer Require Import CoveringFamilyUP MeasureRestriction.
From Allard Require Import AllardLocalLimitStationary.
From Federer Require Import MetricDensities PositiveMetricDensityCarrier MeasureAlmostUP
  InnerNearestUP InnerConvex InnerNormTopologyAdapters NormRegularityLocal NormRegularityOperations.
From Federer1959 Require Import NearestPointDisplacements.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import InnerNormInequalities MeasureSupportLaws.
From OpenAI2026aer Require Import FailureTent InitialInfluence TentGeometry CurvaturePower.
From OpenAI2026aer Require Import OpenTube BorelJacobian ChartRestriction InwardOpenSurface LiftCurvature.
From Allard Require Import AllardLocalFirstVariation.
From Allard Require Import AllardLocalVarifoldRestriction.
From OpenAI2026aer Require Import TubeTilt TiltBlock ShapeTrace.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedRoom.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Variable k : R.
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).


Variables (b : X) (horizontal : X -> Y) (bad : set X) (U O : set X)
  (V : set (bundle U) -> \bar R).
Local Notation V0 := (@allard_local_open_restrict R n m U O V).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation mu0 := (@local_varifold_weight R n m O V0).
Hypotheses (oo : open O) (ob : O b).


(** Source for [aer_glued_room]: blueprint ce:center and ce:weights.
    The support cone places each relevant point of the original
    cylinder in the smaller tube once its horizontal component
    is sufficiently small. *)
Lemma aer_glued_room :
  (forall x, U x -> measure_support mu x -> bad x -> N (x-b) <= 2*NT (horizontal x)) ->
  exists r, 0 < r /\ forall x,
    U x -> measure_support mu x -> bad x -> NT (horizontal x) < r -> O x.
Proof.
move=> cone.
have [r rp room] := (metricType_numDomainType.nbhs_mdistP b O).1
  (open_nbhs_nbhs (conj oo ob)).
exists (r/2); split; first by rewrite divr_gt0.
move=> x ux sx bx low; apply: room.
rewrite /= metric_sym inner_metric_distanceE.
have le := cone _ ux sx bx.
by lra.
Qed.

(** Source for [aer_glued_density]: blueprint ce:new-typical,
    eq:ce:typical. The density at the centre agrees with that
    of the restricted weight. *)
Lemma aer_glued_density (q : R) :
  partial_function_graph (metric_density m mu) b q%:E ->
  partial_function_graph (metric_density m mu0) b q%:E.
Proof.
exact (@allard_density_local_agreement R X m mu0 mu O b oo ob
  (fun A sub => @allard_local_open_restrict_weight_agree R n m U O V A sub) _).2.
Qed.

Variable S : set X.
Local Notation Q := (@allard_finite_tangent_projector R n m S).
Local Notation HS := (hom_norm hB hB (@coordinate_basisP R n)).
Local Notation G := (projection_grassmann R n m).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S) (sb : S b).

(** Source for [aer_glued_tilt]: blueprint ce:weights, before
    eq:ce:payingweights. The tangent projector is continuous
    in the Hilbert space of endomorphisms. *)
Lemma aer_glued_tilt (P : G) :
  Q b = set_val P -> exists r, 0 < r /\
  forall y, forall sy : S y, N (y-b) < r -> aer_tilt (aer_tangent_plane surface sy) P <= 1/32.
Proof.
move=> eqn.
pose b0 : metric_subset S := exist _ b (mem_set sb).
have cont := @aer_tangent_continuous R n m S (metric_subset S) (set_val : metric_subset S -> X)
  surface (@metric_subset_inclusion_continuous R X S) (fun z => set_valP z).
have four : 0 < (4:R) by rewrite ltr0n.
have center : @metric_open_ball R HN (Q b) (1/4) (Q b).
  by rewrite /metric_open_ball /= mdistxx divr_gt0.
have near := cont b0 _ (open_nbhs_nbhs (conj (@metric_open_ball_open R HN (Q b) (1/4)) center)).
have [r rp enter] := (metricType_numDomainType.nbhs_mdistP b0 _).1 near.
exists r; split=> // y sy high.
pose y0 : metric_subset S := exist _ y (mem_set sy).
have hit : mdist b0 y0 < r.
  by rewrite metric_sym metric_subset_distanceE inner_metric_distanceE.
have le := enter _ hit.
change (is_true (@mdist R HN (Q b) (Q y) < 1/4)) in le.
rewrite metric_sym inner_metric_distanceE in le.
change (is_true (HS (Q y-Q b) < 1/4)) in le.
have low : 0 <= HS (Q y-Q b) := inner_norm_nonnegative _ _.
rewrite aer_tilt_distance aer_tangent_planeE -eqn expr2.
by nra.
Qed.

(** Source for [aer_glued_nearest_centre]: blueprint ce:center,
    eq:ce:geometry. The centre is a fixed point of projection
    in every tube that contains it. *)
Lemma aer_glued_nearest_centre (tube : @aer_nearest_tube R n m S O k) :
  point S b = b.
Proof.
have [near uniq] := federer1959_nearest_point_specification (aer_tube_unique tube ob).
symmetry; apply: (uniq b); constructor; first exact (subset_closure sb).
by move=> y _; rewrite subrr inner_norm0; exact: inner_norm_nonnegative.
Qed.
End GluedRoom.
