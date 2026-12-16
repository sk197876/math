(** OpenAI (2026), Proposition 7.3. Regularity from the comparison graph, the failed projections and the signed estimate *)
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
From Federer Require Import CriticalManifoldClassLaws.
From OpenAI2026aer Require Import GluedOpenPatch GluedReference GluedCriterionPatch
  InwardChartComposition InwardSignedCentre.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedEstimate.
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

Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Variables (horizontal : X -> Y) (graph : Y -> X) (Q j h d : nat)
  (Xi : E -> J) (D : E -> H) (failures : set (Y * R)) (bad : set X) (K C : R)
  (a0 b0 c M : R) (H0 : projection_grassmann R n m).
Local Notation b := (graph 0).
Local Notation base t := (@metric_open_ball R Y 0 t).
Local Notation disk t := (@metric_closed_ball R Y 0 t).
Local Notation ball t := (@metric_open_ball R X b t).
Local Notation patch t := (graph @` base t : set X).
Variables (I S W : set X) (A : set Y) (L : Hom T E) (V : set (bundle I) -> \bar R).
Local Notation mu := (@local_varifold_weight R n m I V).
Local Notation variation := (@allard_local_total_first_variation R n m I V).
Local Notation t := (aer_tent failures).
Local Notation tent x := (t (horizontal x)).
Local Notation mean := (@aer_mean_field R n Xi).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation bend x := (N (mean x)+`|(dn x : HN)|).
Local Notation J0 := ((2+(m+d.-1))%N%:R:R).
Local Notation kappa := (1/(8*(2*J0+4))).
Hypotheses (mn : (0 < m <= n)%N) (qp : (0 < Q)%N) (oi : open I) (ib : I b)
  (integral : is_local_integral_varifold V) (stationary : variation I = 0%E)
  (density : partial_function_graph (metric_density m mu) b (Q%:R:R)%:E)
  (proj : forall x y, NT (horizontal x-horizontal y) = N (set_val H0 (x-y)))
  (lip : forall x y, NT (horizontal x-horizontal y) <= N (x-y))
  (limits : aer_failure_limits failures K) (k1 : 1 < K)
  (bound : forall x ell, failures (x,ell) -> ell <= 1)
  (mp : 0 < M) (small : 0 < a0 <= 1) (bp : 0 < b0) (cp : 0 < c)
  (pairs : @aer_inward_failed_pairs R n m I V H0 horizontal bad j a0 b0 c M failures)
  (cone : forall x, I x -> measure_support mu x -> bad x -> N (x-b) <= 2*NT (horizontal x))
  (order : (m+4 <= j)%N) (Cp : 0 < C)
  (chart : is_norm_coordinate_system GN GT S W A horizontal graph h.+2)
  (zero : A 0) (high : @is_euclidean_submanifold R n m h.+2 S)
  (origin : has_norm_differential NT N A graph 0 L)
  (iso : forall x, N (L x) = NT x)
  (plane : @allard_finite_tangent_projector R n m S b = set_val H0)
  (tensor : @aer_reference_tensor R n m S Xi)
  (der : @aer_tangential_derivative R n m S mean D)
  (height : exists e, 0 < e /\ forall x, ball e x -> measure_support mu x ->
    N (x-graph (horizontal x)) <= C*(tent x)^+j)
  (curvature : forall y, S y -> bend y <= C*(tent y)^+(2*j-4)%N)
  (hp : (4 <= h)%N) (p4 : (4 <= d)%N)
  (signed : forall k1, 0 < k1 -> exists C t1,
    @aer_inward_signed_centre R n m h Q k1 kappa C t1).


(** Source for [aer_glued_estimate]: blueprint ce:center, ce:weights
    and in:finish. The input height is measured at the horizontal
    coordinate of the point in the original varifold. All tubes,
    restrictions of the varifold, changes of coordinates and
    tests on the failed balls are constructed in the proof. *)
Theorem aer_glued_estimate : @OpenAI2026aer.RegularityStatement.aer_regular_points R n m I V b.
Proof.
have [r0 [p0 criterion]] := @aer_inward_graph_regularity R n m horizontal graph Q
  S W A h d L chart zero high hp origin iso mn qp p4 signed.
have two : (2 <= h.+2)%N := leq0n h.
have three : (3 <= h.+2)%N := leq_trans (isT : (1 <= 4)%N) hp.
have ch := @aer_inward_coordinate_order R m n S W A horizontal graph h.+2 chart 2 two.
have low := @critical_submanifold_lower_class R n m h.+2 2 S two high.
have smooth := @critical_submanifold_lower_class R n m h.+2 3 S three high.
have [s [k [e [sp ep es [ca forward coord] [regular xi dd curv choose]]]]] :=
  @aer_glued_reference R m n S W A horizontal graph L Xi D H0 ch zero origin
    iso lip low smooth tensor der plane.
have [a ap enter] := (metricType_numDomainType.nbhs_mdistP b I).1
  (open_nbhs_nbhs (conj oi ib)).
have [u [up estimate]] := height.
pose l := Num.min e (Num.min a (Num.min u (1/(2*C)))).
have pos : 0 < 2*C by rewrite mulr_gt0.
have lp : 0 < l by rewrite /l !lt_min ep ap up divr_gt0.
have [le la lu lc] : [ /\ l <= e, l <= a, l <= u & l <= 1/(2*C) ].
  by split; rewrite /l !ge_min !lexx ?orbT.
have [tube slope] := choose l (introT andP (conj lp le)).
have sub : ball l `<=` I by move=> x hx; exact (enter x (lt_le_trans hx la)).
have size x (hx : ball l x) : N (x-b) < l.
  by move: hx; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have small0 x (hx : ball l x) : 2*C*N (x-b) <= 1.
  by rewrite mulrC -ler_pdivlMr //; exact (le_trans (ltW (size x hx)) lc).
have ls : l <= s.
  apply: le_trans le _; apply: le_trans _ es.
  by apply: (ler_peMl (ltW ep)); rewrite ler1n.
have hb := norm_coordinate_cancel chart zero.
have over x (hx : ball l x) : patch s (graph (horizontal x)).
  exists (horizontal x)=> //.
  have le0 := lip x b; rewrite hb subr0 in le0.
  have cap := size x hx.
  rewrite /metric_open_ball /= inner_metric_distanceE sub0r inner_normN.
  exact (le_lt_trans le0 (lt_le_trans cap ls)).
have vert x (hx : ball l x) := estimate x (lt_le_trans hx lu).
have j2 := leq_trans (isT : (2 <= 4)%N) (leq_trans (leq_addl m 4) order).
have bound0 := @aer_glued_height R n m k b horizontal failures K C j Cp j2 lip hb limits bound
  (patch s) (ball l) tube graph mu small0 over vert.
have bend0 y (sy : patch s y) :
    N (mean y)+`|(@aer_normal_derivative R n m (patch s) D y : HN)| <= C*(tent y)^+(2*j-4)%N.
  have co : base s `<=` disk s by move=> z oz; exact (ltW oz).
  have [ow same _ _] := @aer_inward_geodesic_patch R m n S W A horizontal graph ch
    (base s) (disk s) (patch s) (@metric_open_ball_open R Y 0 s) co ca erefl.
  have ss : S y by rewrite same in sy; exact sy.1.
  have eq := @aer_glued_projector R n m S low (patch s) y
    (aer_tube_manifold tube) ss sy.
  have tangent : norm_tangent_cone N (patch s) y = norm_tangent_cone N S y.
    rewrite same in sy *; exact (@aer_inward_open_tangent R n S _ ow y sy.2).
  by rewrite /aer_normal_derivative (eq tangent); exact (@curvature y ss).
pose r := Num.min r0 (l/8).
have rp : 0 < r by rewrite /r lt_min p0 divr_gt0.
have rr : r <= r0 by rewrite /r ge_min lexx.
have rl : r <= l/8 by rewrite /r ge_min lexx orbT.
have room : 4*r < l.
  rewrite ler_pdivlMr // in rl.
  apply: lt_le_trans _ rl.
  by rewrite mulrC ltr_pM2l // ltr_nat.
have rs : r < s.
  apply: le_lt_trans _ (lt_le_trans room ls).
  by apply: (ler_peMl (ltW rp)); rewrite ler1n.
have inside : @metric_closed_ball R X b (4*r) `<=` ball l.
  move=> x hx; exact (le_lt_trans hx room).
exact (@aer_glued_criterion_patch R n m k horizontal graph s r Q j Xi D failures bad K C
  a0 b0 c M H0 (ball l) (W `&` (horizontal @^-1` base s)) I tube V sub integral stationary
  coord forward rp rs inside (andP mn).2 oi density mp small bp cp proj lip slope
  regular xi dd curv limits k1 bound pairs cone order Cp bound0 bend0
  (criterion r (introT andP (conj rp rr)))).
Qed.
End GluedEstimate.
