(** OpenAI (2026), Lemma 6.2. The area of a subset of the chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom NormRegularity NormDifferentialUP
  NormClassOneUP.
From Federer Require Import NormAffineDilationDifferentials NormRegularityOperations
  NormDifferentialChain NormDifferentialLocal NormDifferentialArithmetic
  NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLinearJacobian FiniteCoordinates
  HilbertFormCompactness EuclideanHomOperator InnerNormInequalities.
From Federer Require Import CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact.
From OpenAI2026aer Require Import BaseDilation DilationBall DilationJacobian
  CoordinateTest ScalarMetric DilationMetric SelectionChart DilationChart
  HeightCoordinates SelectionInterior SelectionStep NearestTube.
From Federer Require Import MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Federer1959 Require Import NearestPointContinuity.
From Federer Require Import NormDifferentialDirectional NormCoordinateSystemUP
  InnerNormDifferential InnerNearestUP InnerConvex EuclideanRectangularAdjoint
  NormalConeUP.
From OpenAI2026aer Require Import ChartCoordinates DilationRoom InwardHigher
  ContactInterior ContactNearest ContactTaylor ContactDual.

From Federer Require Import HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  TopologicalBorel BorelFamilyBasic BorelContinuousRegion BorelFunctionUP
  BorelFunctionBasic MeasureUP MeasureBasic MeasureRestriction MeasurePushforward.
From OpenAI2026aer Require Import ContactBaseRoom CoordinateGradient CompactCoordinates.

From OpenAI2026aer Require Import ContactMassOrder ContactCombination
  FluxPlacement FluxPlacementBalls FluxPlacementOrder ContactWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section FluxArea.
Variables (R : realType) (m n : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation T := (R_n R m).
Local Notation E := (R_n R n).
Local Notation H := (Hom T E).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Local Notation e := (@coordinate_basis R m).
Variables (S U W : set X) (A : set Y) (phi : E -> T) (psi : T -> E).
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).

Variables (k : R) (tube : @aer_nearest_tube R n m S U k)
  (M : T -> H) (b : nat).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M z))
  (bp : (2 <= b)%N) (convex : is_inner_convex A)
  (reg : norm_class GT GN A psi b) (high : cls A psi b k)
  (metric : aer_contact_interior_metric A psi k)
  (narrow : forall z, A z -> k*NT z <= 1/6).

Variables (Q : set Y).
Hypotheses (qa : Q `<=` A).
Local Notation patch := (psi @` Q).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation area :=
  (measure_pushforward (phi : X -> Y) (measure_restrict Ha patch)).

(** Source for [aer_flux_area]: blueprint eq:pk:bad-mass.
    Apply the Lipschitz bound to the parameterisation
    on the compact part of its domain. *)
Lemma aer_flux_area (Z : set Y) : Z `<=` Q ->
    (area Z <= ((2:R)^+m)%:E * vol Z)%E.
Proof.
move=> zq.
have lip : @is_metric_lipschitz_bound R Y X Q psi 2.
  split; first exact (ler0n R 2).
  move=> v u qv qu; rewrite !inner_metric_distanceE.
  exact (@aer_contact_chart_distance R m n A psi M b k bp
    (aer_tube_curvature tube) convex reg high dm metric narrow u v (@qa _ qu) (@qa _ qv)).2.
rewrite (aer_compact_coordinate_mass chart qa) (setIidr zq)
  -(@euclidean_hausdorff_spherical_lebesgue R m Z).1.
exact (@hausdorff_lipschitz_on_bound R Y X Q psi 2 m Z lip zq).
Qed.

Local Notation measure := (set Y -> \bar R).
Variables (nu rho tilt cost : measure) (q : R).
Local Notation tau := (@aer_contact_total R Y rho tilt cost).
Variables (y : Y) (l : R).
Local Notation placed := (@aer_flux_placed R m y l).
Local Notation mid := (@aer_contact_midpoint R m (16*1)).

(** Source for [aer_flux_area_order]: blueprint eq:pk:bad-mass.
    The tilt and the cost enter only by nonnegativity.
    There is no density requirement on the excluded set. *)
Theorem aer_flux_area_order (L : R) :
    0 < l -> C y (4* l) `<=` Q -> 0 <= q -> q*2^+m <= L ->
    is_measure rho -> is_measure tilt -> is_measure cost ->
    @aer_contact_mass_order R Y nu area rho q ->
    forall H0, H0 `<=` C mid (4*1) ->
      (placed nu H0 <= L%:E * vol H0 + placed tau H0)%E.
Proof.
move=> lp sub qn size mr mt mc order.
have pn := exprn_ge0 m (ler0n R 2).
have ln := le_trans (mulr_ge0 qn pn) size.
apply: (@aer_flux_placed_order R m y l lp nu tau L
  (@aer_contact_total_measure R Y rho tilt cost mr mt mc) ln).
move=> Z small; have contained := subset_trans small sub.
apply: le_trans (order Z).1 _.
rewrite addeC; apply: leeD.
- have en : (0 <= q%:E)%E by rewrite lee_fin.
  apply: le_trans (lee_wpmul2l en (aer_flux_area contained)) _.
  rewrite muleA -EFinM.
  by apply: (lee_wpmul2r (measure_nonnegative (euclidean_lebesgue_is_measure R m) Z));
    rewrite lee_fin.
rewrite /aer_contact_total.
have ht : (rho Z <= rho Z + tilt Z)%E by exact: leeDl (measure_nonnegative mt Z).
apply: le_trans ht _; exact: leeDl (measure_nonnegative mc Z).
Qed.
End FluxArea.
