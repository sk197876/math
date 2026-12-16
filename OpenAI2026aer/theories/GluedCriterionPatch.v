(** OpenAI (2026), Proposition 7.3. The horizontal patch used in the regularity criterion *)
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
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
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
From Federer Require Import PartialFunctionUP InnerNormedTopology.
From OpenAI2026aer Require Import InwardEntrySelection InwardFailedEntries
  GluedRoom GluedHeight GluedProper InwardGraphRegularity InwardFailedTransfer
  ShapeTrace TubeTilt TiltBlock.
From OpenAI2026aer Require Import RegularityStatement.
From Federer Require Import LipschitzUP.
From OpenAI2026aer Require Import GluedGraphPatch GluedCriterion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedCriterionPatch.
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



Variables (horizontal : X -> Y) (graph : Y -> X) (s r : R) (Q j : nat)
  (Xi : E -> J) (D : E -> H) (failures : set (Y * R)) (bad : set X) (K C : R)
  (a0 b0 c M : R) (H0 : projection_grassmann R n m).
Local Notation b := (graph 0).
Local Notation base t := (@metric_open_ball R Y 0 t).
Local Notation disk t := (@metric_closed_ball R Y 0 t).
Local Notation S := (graph @` base s : set X).
Variables (U W I : set X) (tube : @aer_nearest_tube R n m S U k)
  (V : set (bundle I) -> \bar R).
Local Notation p := (point S).
Local Notation W0 := (W `&` (horizontal @^-1` base r) : set X).
Local Notation O := (U `&` (p @^-1` W0)).
Local Notation mu := (@local_varifold_weight R n m I V).
Local Notation variation := (@allard_local_total_first_variation R n m I V).
Hypotheses (ui : U `<=` I)
  (integral : is_local_integral_varifold V) (stationary : variation I = 0%E)
  (coord : is_norm_coordinate_system GN GT S W (base s) horizontal graph 2%N)
  (forward : @is_metric_lipschitz_bound R Y X (disk s) graph 2)
  (rp : 0 < r) (rs : r < s) (bu : @metric_closed_ball R X b (4*r) `<=` U).
Local Notation t := (aer_tent failures).
Local Notation h x := (t (horizontal x)).
Local Notation mean := (@aer_mean_field R n Xi).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation bend x := (N (mean x)+`|(dn x : HN)|).
Hypotheses (mn : (m <= n)%N) (oi : open I) (density :
    partial_function_graph (metric_density m mu) b (Q%:R:R)%:E)
  (mp : 0 < M) (small : 0 < a0 <= 1) (bp : 0 < b0) (cp : 0 < c)
  (proj : forall x y, NT (horizontal x-horizontal y) = N (set_val H0 (x-y)))
  (lip : forall x y, NT (horizontal x-horizontal y) <= N (x-y))
  (slope : forall y, forall sy : S y,
    aer_tilt (aer_tangent_plane (aer_tube_manifold tube) sy) H0 <= 1/32)
  (regular : @is_euclidean_submanifold R n m 3 S)
  (tensor : @aer_reference_tensor R n m S Xi)
  (der : @aer_tangential_derivative R n m S mean D)
  (curv : @aer_tensor_derivative_bound R n S k Xi)
  (limits : aer_failure_limits failures K) (k1 : 1 < K)
  (bound : forall x ell, failures (x,ell) -> ell <= 1)
  (pairs : @aer_inward_failed_pairs R n m I V H0 horizontal bad j a0 b0 c M failures)
  (cone : forall x, I x -> measure_support mu x -> bad x -> N (x-b) <= 2*NT (horizontal x))
  (order : (m+4 <= j)%N) (Cp : 0 < C)
  (height : forall x, U x -> measure_support mu x ->
    [ /\ N (x-p x) <= N (x-b)/2, N (x-p x) <= C*(h x)^+j &
      N (x-p x) <= C*2^+j*(h (p x))^+j ])
  (mean_bound : forall y, S y -> bend y <= C*(h y)^+(2*j-4)%N).


(** Source for [aer_glued_criterion_patch]: blueprint ce:center and
    ce:weights. Cut the large graph by a smaller horizontal ball.
    The ambient closed ball of radius four times the new radius
    lies inside the original tube. *)
Theorem aer_glued_criterion_patch :
  @aer_inward_graph_criterion R n m horizontal graph Q r ->
  @OpenAI2026aer.RegularityStatement.aer_regular_points R n m I V b.
Proof.
have sub : disk r `<=` base s by move=> x hx; exact (le_lt_trans hx rs).
have cs : disk r `<=` disk s by move=> x hx; exact (le_trans hx (ltW rs)).
have near : @is_metric_lipschitz_bound R Y X (disk r) graph 2.
  by split; [exact forward.1 | move=> x y cx cy; exact (forward.2 _ _ (cs _ cx) (cs _ cy))].
have [ow same _ cap] := @aer_glued_graph_patch R m n S W (base s) horizontal graph r
  coord rp sub lip near.
have zero : base r 0 by rewrite /metric_open_ball /= mdistxx.
have at0 := sub _ (ltW zero).
have sb : S b by exists 0.
have ub : U b.
  apply: (@bu b); by rewrite /metric_closed_ball /= mdistxx mulr_ge0 // ltW.
have hit : O b.
  split=> //.
  have eq := @aer_glued_nearest_centre R n m k b U ub S sb tube.
  rewrite /preimage /= eq.
  have h : (graph @` base r) b by exists 0.
  by rewrite same in h; exact h.2.
have bound0 x y (sx : S x) (sy : S y) :
    N (x-y) <= 2*NT (horizontal x-horizontal y).
  have [u ou ex] := sx; have [v ov ey] := sy.
  rewrite -ex -ey (norm_coordinate_cancel coord ou) (norm_coordinate_cancel coord ov).
  have h := forward.2 u v (ltW ou) (ltW ov); by rewrite !inner_metric_distanceE in h.
have size y (ty : (S `&` W0) y) : N (y-b) <= 2*r.
  by apply: cap; rewrite same.
exact (@aer_glued_criterion R n m k S U W0 I tube V ow ui integral stationary
  horizontal graph r Q j Xi D failures bad K C a0 b0 c M H0 mn oi density
  mp small bp cp proj lip (norm_coordinate_cancel coord at0) bound0 slope
  regular tensor der curv limits k1 bound pairs cone order Cp height mean_bound
  bu (esym same) size hit).
Qed.
End GluedCriterionPatch.
