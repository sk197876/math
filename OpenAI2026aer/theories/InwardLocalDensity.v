(** OpenAI (2026), Lemma 8.1. The density bound at the mesh size. *)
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
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  RadialWeights BaseDistance InwardChartRadius InwardCutoffProfile InwardWeightEstimate
  InwardCollarDepth InwardMesh InwardCover InwardCellWeights InwardChartFamily
  InwardCutDensity InwardScales InwardSmallness.
From Federer Require Import CoveringFamilyUP MeasureRestriction.
From Allard Require Import AllardLocalLimitStationary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardLocalDensity.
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
Local Notation nu := (measure_pushforward p weight).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D true).
Local Notation tau := (fun Z => (proj tilt Z + proj ref Z)%E).
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (ob y r)).
Hypotheses (geo : aer_selection_tube k S Xi D true V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A).
Local Notation carrier := (U `&` measure_support weight).
Variables (s rho : X -> R) (u : X -> X) (B0 : R).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation normd := (fun y => `|(dn y : HN)|).
Local Notation curvature := (fun y => N (aer_mean_field Xi y)+normd y).
Local Notation h := (@aer_inward_sigma R).
Local Notation t r d := (aer_inward_interior r (h d)).
Local Notation l r d L := (aer_inward_mesh r (h d) L).
Local Notation enter r := (forall x, NT x < r -> Q x).
Local Notation e := (@aer_inward_charge_size R).


(** Source for [aer_inward_height_control]: blueprint eq:in:localdensity.
    Use the height and curvature estimates on the relative
    support above the open disk. *)
Definition aer_inward_height_control (d r : R) :=
  forall x, carrier x -> s (p x) < r^+2 ->
    N (x-p x) <= d*r /\ curvature (p x) <= B0*(d*r).

(** Source for [aer_inward_density_law]: blueprint eq:in:localdensity.
    The charge is measured on the ball of twenty times the
    mesh size and divided by the m-th power of the mesh size. *)
Definition aer_inward_density_law (L X0 a : R) :=
  forall d r, 0 < d -> 0 < r <= a ->
    0 < h d -> 8*h d <= 1 -> d*r <= l r d L -> 4*k*(d*r) <= 1 ->
    enter r -> aer_inward_height_control d r ->
    forall y, NT y <= t r d ->
      (tau (patch y (4*(5* l r d L))) <= (e L X0 d* l r d L ^+ m)%:E)%E.

Hypotheses (mn : (m <= n)%N) (origin : A 0) (ub : U (psi 0))
  (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho).
Variables (f df : R -> R) (M : R).
Hypotheses (profile : aer_inward_profile f df M) (bn : 0 <= B0).

(** Source for [aer_inward_density_constants]: blueprint eq:in:localdensity.
    Choose the enlargement before the mesh. The collar margin
    keeps each support of the local test in the original disk. *)
Theorem aer_inward_density_constants :
  exists L X0 a, [ /\ 20 <= L, 0 <= X0, 0 < a & aer_inward_density_law L X0 a ].
Proof.
have [L [X0 [a [wide xn ap law]]]] :=
  @aer_inward_cut_density R n m S U k tube Xi D true V P mn geo f df M B0 profile bn
    W A Q phi psi chart origin ub cq qa s rho u dist normal.
exists L,X0,a; split=> //.
move=> d r dp /andP[rp ra] hp tiny height thin inside control y ny.
have large : 1 <= L by apply: (le_trans _ wide); rewrite ler1n.
have [size _ _ _] := @aer_inward_mesh_size R r (h d) L rp hp tiny large.
have fit := @aer_inward_enlargement R m r (h d) L rp hp tiny large.
have lp := (andP size).1.
have yr : NT y < r.
  apply: (fit y y ny).
  by rewrite mdistxx; exact (mulr_ge0 (le_trans ler01 large) (ltW lp)).
have charge := law r (l r d L) (d*r) y (andb_true_intro (conj rp ra)) size
  (andb_true_intro (conj (ltW (mulr_gt0 dp rp)) height)) thin inside control yr
  (fun x hx => fit y x ny hx).
have [_ ratio] := @aer_inward_mesh_ratio R L large r d rp dp.
by rewrite ratio [X0*((4*L)^+2*_)]mulrA in charge.
Qed.
End InwardLocalDensity.
