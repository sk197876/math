(** OpenAI (2026), Proposition 7.4. The centre of the smaller patch. *)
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
From Federer Require Import PartialFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCentreDomain.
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


(** Source for [aer_inward_centre_support]: blueprint ce:center.
    A positive density puts the centre in the support. *)
Lemma aer_inward_centre_support : measure_support weight b.
Proof.
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
rewrite measure_support_formula=> -[O [oo null] ob].
have positive : positive_metric_density_carrier m weight b.
  by exists (q%:R)%:E; split=> //; rewrite lte_fin ltr0n.
have mw := local_varifold_weight_is_measure integral.1.
exact (@positive_metric_density_carrier_closed_support R X m weight (~` O) mw
  (open_closedC oo) (ltac:(by rewrite /measure_almost_everywhere setCK)) b positive ob).
Qed.

(** Source for [aer_inward_centre_value]: blueprint ce:weights.
    The nearest point of the centre is the centre itself. *)
Lemma aer_inward_centre_value : s (p b) = 0.
Proof.
have sb : S b by rewrite -img; exists (0:T).
have [near uniq] := federer1959_nearest_point_specification (aer_tube_unique tube ub).
have eqn : p b = b.
  symmetry; apply: (uniq b); constructor; first exact (subset_closure sb).
  by move=> y _; rewrite subrr inner_norm0; exact: inner_norm_nonnegative.
by rewrite eqn (norm_coordinate_cancel chart (@qa _ (@dq _ zero))) inner_norm0 expr0n.
Qed.

Variable horizontal : X -> Y.
Hypothesis contraction : forall y, S y -> NT (horizontal y) <= N (y-b).
Local Notation ball r := (S `&` [set y | s y < r^+2]).

(** Source for [aer_inward_centre_comparison]: blueprint ce:weights.
    The horizontal projection has norm at most one. A single
    constant suffices for the three comparisons of distances. *)
Lemma aer_inward_centre_comparison :
  exists L : R, [ /\ 0 < L,
    forall x, U x -> NT (horizontal (p x)) <= L*rho (p x),
    forall x, U x -> N (p x-b) <= L*rho (p x) &
    forall r, 0 < r -> forall y, ball r y -> NT (horizontal y) <= L*r ].
Proof.
have [L [lp cap]] := @aer_inward_geodesic_comparison R m n S0 W A phi psi chart
  D0 Q S zero dq cq qa img convex.
exists L; split=> //.
- move=> x ux; have sx := aer_tube_range tube ux.
  exact (le_trans (@contraction _ sx) (cap _ sx)).
- move=> x ux; exact (cap _ (aer_tube_range tube ux)).
move=> r rp y [sy small].
have low : rho y <= r.
  by rewrite -(ler_sqr (inner_norm_nonnegative hA _) (ltW rp)); exact (ltW small).
exact (le_trans (@contraction _ sy) (le_trans (cap _ sy) (ler_wpM2l (ltW lp) low))).
Qed.
End InwardCentreDomain.
