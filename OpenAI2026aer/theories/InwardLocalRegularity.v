(** OpenAI (2026), Propositions 7.4 and 8.4. Regularity from the tests on small balls *)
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
From Federer Require Import LipschitzUP HomInnerCoordinates.
From OpenAI2026aer Require Import InwardControlChart InwardCentreDomain InwardSignedCentre
  CollarInterval CentreExclusion CentreRegularity FailedBalls RegularityStatement
  FailureTent CentreData TensorDerivative InitialInfluence.
From Federer Require Import PartialFunctionUP.
From OpenAI2026aer Require Import InwardRegularity InwardLocalSeparation InwardLocalBounds
  CentreDensity CentreUniform CentreEstimates CentreScale TubeMaximum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardLocalRegularity.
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
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Variables (S0 W : set X) (A D0 Q : set Y) (phi : E -> T) (psi : T -> E).
Hypotheses (geo : aer_selection_tube k S Xi D true V P)
  (chart : is_norm_coordinate_system GN GT S0 W A phi psi 2%N)
  (od : open D0) (zero : D0 0) (dq : D0 `<=` Q) (cq : compact Q)
  (convex : is_inner_convex Q) (qa : Q `<=` A) (img : psi @` D0 = S).
Local Notation W0 := (W `&` (phi @^-1` D0)).
Local Notation b := (psi 0).
Local Notation rho := (fun y => NT (phi y)).
Local Notation s := (fun y => (rho y)^+2).
Variable q : nat.
Hypotheses (qp : (0 < q)%N) (ub : U b)
  (den : partial_function_graph (metric_density m weight) b (q%:R:R)%:E).
Variables (d j : nat).
Local Notation J0 := ((2+(m+d.-1))%N%:R:R).
Local Notation kappa := (1/(8*(2*J0+4))).
Local Notation B0 := (@euclidean_inner_product R m).
Hypotheses (jp : (4 <= j)%N) (surface : @is_euclidean_submanifold R n m j S0)
  (reg : norm_class GT GN A psi j) (mn : (0 < m <= n)%N) (p4 : (4 <= d)%N)
  (gauss : forall x (M : Hom T E), A x -> has_norm_differential NT N A psi x M ->
    forall v, B (M x) (M v) = B0 x v)
  (signed : forall k1, 0 < k1 -> exists C t1,
    @aer_inward_signed_centre R n m j q k1 kappa C t1).
Local Notation Tan := (norm_tangent_cone N S).
Variables (horizontal : X -> Y) (failures : set (Y * R)).
Variables (K0 L0 : R) (G0 : set Y) (graph : Y -> X).
Hypotheses (contraction : forall y, S y -> NT (horizontal y) <= N (y-b))
  (lip : is_metric_lipschitz_bound G0 graph L0) (Lp : 0 < L0)
  (inverse : forall y, S y -> G0 (horizontal y) /\ graph (horizontal y) = y).
Local Notation foot := (fun x : X => horizontal (p x)).
Local Notation tent := (fun x : X => aer_tent failures (foot x)).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation normd := (fun y => `|(dn y : HN)|).
Local Notation curvature := (fun y => N (aer_mean_field Xi y)+normd y).
Variables (a0 b0 c C : R) (i : nat).
Local Notation failed := (aer_failed_balls V tube phi a0 b0 c).
Hypotheses (a0p : 0 < a0) (bp : 0 < b0) (cp : 0 < c)
  (Cp : 0 < C) (order : (m+4 <= i)%N)
  (limits : aer_failure_limits failures K0) (k1 : 1 < K0)
  (bound : forall x ell, failures (x,ell) -> ell <= 1)
  (height : forall x, U x -> measure_support weight x -> N (x-p x) <= C*(tent x)^+i)
  (bend : forall x, U x -> curvature (p x) <= C*(tent x)^+(2*i-4)%N)
  (separation : @aer_inward_local_separation R n m U V S k s tube horizontal phi
    failures a0 b0 c i).


(** Source for [aer_inward_local_regularity]: blueprint ce:center,
    ce:weights, in:collar and in:finish. The witnesses used
    in the curvature and maximum estimates now lie inside
    the smaller chart. No failed-ball test is required at the
    boundary of the chart. *)
Theorem aer_inward_local_regularity : @aer_regular_points R n m U V b.
Proof.
apply: contrapT=> singular.
have [ow _ _ _] := @aer_inward_geodesic_patch R m n S0 W A phi psi chart
  D0 Q S od dq qa img.
have sb := @aer_inward_centre_support R n m k S U Xi D V P psi geo q qp den.
have atb := @aer_inward_centre_value R n m k S U tube S0 W A D0 Q phi psi chart
  zero dq qa img ub.
have [L [lp compare base_bound small]] := @aer_inward_centre_comparison R n m k
  S U tube S0 W A D0 Q phi psi chart zero dq cq convex qa img horizontal contraction.
have [u [K [Z [DZ [dist ck ks kw [field tang rad control]]]]]] :=
  @aer_inward_geodesic_control R n m k S U tube Xi D V P S0 W A D0 Q phi psi
    geo chart od zero dq cq qa img q qp ub den d j jp surface reg mn p4 gauss signed.
have [high [tensor [dh [_ [curv [integral [stationary [proper dp]]]]]]]] := geo.
have inv r (range : 0 < r <= 1) y (by0 : (S `&` [set z | s z < r^+2]) y) :
    [ /\ G0 (horizontal y), graph (horizontal y) = y & NT (horizontal y) <= L*r ].
  have [hit same] := @inverse _ by0.1.
  split=> //; exact (small _ (andP range).1 _ by0).
have [centre maximum] := @aer_inward_local_bounds R n m U V S K W0 k s rho u tube dist P
  dp integral stationary Xi D d q%:R b mn ub sb atb singular proper ck ks kw p4
  (ler0n R q) high tensor dh phi a0 b0 c C L i (fun _ _ => erefl _) a0p bp cp Cp lp
  order horizontal failures K0 1 L0 G0 graph limits k1 bound compare base_bound height
  bend separation ltr01 Lp lip inv.
have [off _ [d0 [D1 [C1 [B1 [positive geom]]]]]] := centre.
have [d1 [Q1 [c1 [alpha [K1 [signs [balls [grad estimate]]]]]]]] :=
  control _ _ _ _ positive geom.
have [dd dp1 cp1 bp1] := positive.
have [rp qp1 c0 alph kp] := signs.
have [a1 [start [out bounds]]] := aer_centre_interval qp1 (andP dd).1 rp
  geom balls grad estimate.
have j0 : 0 < J0 by rewrite ltr0n.
have kp1 := mulr_ge0 (addr_ge0 ler01 qp1) kp.
apply: (aer_tube_maximum_exclusion dist dp integral.1 proper ck ks p4 tensor
  ow kw field tang rad (andP mn).2 high dh curv stationary qp1 (mulr_ge0 qp1 c0)
  (ltW cp1) (ltW dp1) start bp1 j0 alph kp1 out bounds off).
- move=> e ep.
  exact (aer_centre_density ub integral stationary tube dist limits bound
    lp Cp order compare height base_bound ltr01 Lp lip inv ep).
exact maximum.
Qed.
End InwardLocalRegularity.
