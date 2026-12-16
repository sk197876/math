(** OpenAI (2026), Proposition 7.3. The comparison graph criterion on the original varifold *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedCriterion.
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


Variables (S U W I : set X) (tube : @aer_nearest_tube R n m S U k)
  (V : set (bundle I) -> \bar R).
Local Notation p := (point S).
Local Notation T0 := (S `&` W).
Local Notation q := (point T0).
Local Notation O := (U `&` (p @^-1` W)).
Local Notation V0 := (@allard_local_open_restrict R n m I O V).
Local Notation mu := (@local_varifold_weight R n m I V).
Local Notation mu0 := (@local_varifold_weight R n m O V0).
Local Notation variation := (@allard_local_total_first_variation R n m I V).
Local Notation carrier := (O `&` measure_support mu0).
Hypotheses (ow : open W) (ui : U `<=` I)
  (integral : is_local_integral_varifold V) (stationary : variation I = 0%E).
Local Notation oo := (@aer_inward_open_domain R n m S U W k tube ow).
Local Notation nearest := (@aer_inward_open_nearest R n m S U W k tube).

Variables (horizontal : X -> Y) (graph : Y -> X) (r : R) (Q j : nat)
  (Xi : E -> J) (D : E -> H) (failures : set (Y * R)) (bad : set X) (K C : R)
  (a0 b0 c M : R) (H0 : projection_grassmann R n m).
Local Notation b := (graph 0).
Local Notation cb := (@metric_closed_ball R X b (4*r)).
Local Notation ob := (@metric_open_ball R Y 0 r).
Local Notation t := (aer_tent failures).
Local Notation h x := (t (horizontal x)).
Local Notation mean := (@aer_mean_field R n Xi).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation bend x := (N (mean x)+`|(dn x : HN)|).
Local Notation tube0 := (@aer_inward_open_tube R n m S U W k tube ow).
Hypotheses (mn : (m <= n)%N) (oi : open I) (density :
    partial_function_graph (metric_density m mu) b (Q%:R:R)%:E)
  (mp : 0 < M) (small : 0 < a0 <= 1) (bp : 0 < b0) (cp : 0 < c)
  (proj : forall x y, NT (horizontal x-horizontal y) = N (set_val H0 (x-y)))
  (lip : forall x y, NT (horizontal x-horizontal y) <= N (x-y))
  (zero : horizontal b = 0)
  (chart : forall x y, S x -> S y -> N (x-y) <= 2*NT (horizontal x-horizontal y))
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
  (mean_bound : forall y, S y -> bend y <= C*(h y)^+(2*j-4)%N)
  (bu : cb `<=` U) (img : T0 = graph @` ob)
  (size : forall y, T0 y -> N (y-b) <= 2*r) (at0 : O b).


(** Source for [aer_glued_criterion]: blueprint ce:center and
    ce:weights. The smaller tube is obtained by restricting the
    base of the projection. The pointwise estimates persist on
    its support, while the paired entries of Lemma 7.2 give the
    required mass inside each test ball. *)
Theorem aer_glued_criterion :
  @aer_inward_graph_criterion R n m horizontal graph Q r ->
  @OpenAI2026aer.RegularityStatement.aer_regular_points R n m I V b.
Proof.
move=> criterion.
have sub : O `<=` I by move=> x [ux _]; exact (@ui _ ux).
apply: (@aer_open_regularity R n m I O V sub oo integral.1 b).
have den := @aer_glued_density R n m b I O V oo at0 (Q%:R:R) density.
have short x (ux : U x) (sx : measure_support mu x) :
    N (x-p x) <= N (x-b)/2 by have [le _ _] := @height x ux sx.
have inside := @aer_glued_support_bound R n m k S U W I tube V b r short size.
have [P geo] := @aer_glued_tube R n m k S U W I tube V ow ui integral stationary cb Xi D
  (@euclidean_closed_metric_ball_compact R n b (4*r)) bu inside regular tensor der curv.
have contraction y (_ : T0 y) : NT (horizontal y) <= N (y-b).
  by have le := lip y b; rewrite zero subr0 in le.
have slope0 y (ty : T0 y) :
    aer_tilt (aer_tangent_plane (aer_tube_manifold tube0) ty) H0 <= 1/32.
  have le := @slope y ty.1.
  have eq := @aer_inward_open_projector R n m S U W k tube ow y ty.
  by rewrite /aer_tilt aer_tangent_planeE eq; rewrite /aer_tilt aer_tangent_planeE in le.
have room := @aer_glued_room R n m b horizontal bad I O V oo at0 cone.
have j2 := leq_trans (isT : (2 <= 4)%N) (leq_trans (leq_addl m 4) order).
have physical x (ox : O x) (sx : measure_support mu x) :
    N (x-q x) <= C*(h x)^+j.
  rewrite (nearest ox).2.
  by have [_ le _] := @height x ox.1 sx.
have tests := @aer_inward_graph_tests R n m I V H0 horizontal bad j a0 b0 c M
  T0 O k tube0 mn oi integral stationary mp small proj lip
  (fun x y tx ty => @chart x y tx.1 ty.1) slope0 failures C Cp j2 pairs bound room physical.
pose C0 := C*2^+j+C.
have pos : 0 < C*2^+j by rewrite mulr_gt0 // exprn_gt0.
have nn y i := exprn_ge0 i (aer_tent_bounds ler01 bound (horizontal y)).1.
have high x (ox : O x) (sx : measure_support mu0 x) :
    N (x-q x) <= C0*(h (q x))^+j.
  have support := (@aer_open_support R n m I O V oo integral.1 x ox).1 sx.
  have [_ _ le] := @height x ox.1 support.
  rewrite (nearest ox).2.
  apply: (le_trans le); apply: ler_wpM2r; first exact (nn _ _).
  by rewrite /C0 lerDl ltW.
have curvature x (ox : O x) :
    N (mean (q x)) + `|(@aer_normal_derivative R n m T0 D (q x) : HN)| <=
      C0*(h (q x))^+(2*j-4)%N.
  have ty := aer_tube_range tube0 ox.
  have eq := @aer_inward_open_projector R n m S U W k tube ow _ ty.
  rewrite /aer_normal_derivative eq.
  apply: (le_trans (@mean_bound _ ty.1)); apply: ler_wpM2r; first exact (nn _ _).
  by rewrite /C0 lerDr ltW.
rewrite /aer_inward_graph_criterion -img in criterion.
exact (criterion k O tube0 Xi D V0 P geo at0 den contraction failures K a0 b0 c C0 j
  (andP small).1 bp cp (addr_gt0 pos Cp) order limits k1 bound high curvature tests).
Qed.
End GluedCriterion.
