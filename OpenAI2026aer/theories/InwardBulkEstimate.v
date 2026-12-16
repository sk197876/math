(** OpenAI (2026), Lemma 8.1. The bulk estimates at one scale. *)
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
  InwardFamilyMass InwardAverage ChartVariation InwardDual.
From Federer Require Import CoveringFamilyUP MeasureRestriction.
From Allard Require Import AllardLocalLimitStationary.
From OpenAI2026aer Require Import InwardChosen InwardSelection InwardContinuous
  InwardScales InwardBulkScales InwardSmallness InwardLocalDensity SelectionLaws
  DilationMetric.
From Federer Require Import EuclideanBallVolume MeasureSubsetIntegral.
From OpenAI2026aer Require Import InwardBulkCount InwardBundleBulk InwardCellCharts
  InwardSignedCentre CollarConclusion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardBulkEstimate.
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
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (ob y r)).
Hypotheses (geo : aer_selection_tube k S Xi D true V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).
Local Notation carrier := (U `&` measure_support weight).
Local Notation back := (aer_chart_lift phi psi Q).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (s rho : X -> R) (u : X -> X) (B0 : R).
Hypotheses (ow : open W) (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho).
Variables (d q : nat) (M : R) (f df : R -> R).
Hypotheses (dp : (0 < d)%N) (profile : aer_inward_profile f df M).
Variables (A0 L0 L1 t0 : R).
Hypotheses (ap : 0 < A0) (hn : 0 <= L1) (law : aer_patch_count_law n m k A0 L0 L1 t0).
Local Notation factor := ((2:R)^+m).
Local Notation K := (factor*(1+factor*k^+2)).
Local Notation c := (K+A0*((8+4*q%:R)*L1)).
Local Notation loss := (@aer_inward_scalar_constant R m k A0 L1).
Local Notation low := (A0^-1*euclidean_unit_ball_volume R m).
Local Notation enter r := (forall x, NT x < r -> Q x).
Local Notation far r := (forall y, S y -> ~ W y -> r^+2 <= s y).
Local Notation test r := (@aer_inward_continuous R X S s r).
Local Notation area g a := (is_measure_subset_integral Ha S (real_total_integrand g) a%:E).
Variables (L X0 a1 a2 eta F0 : R).
Hypotheses (room : 20 <= L) (fn : 0 <= F0)
  (density : @aer_inward_density_law R n m k S U tube Xi D V Q psi s B0 L X0 a1)
  (average : @aer_inward_average_law R n m S U V W Q s q a2 eta F0).
Variables (j : nat) (k1 J0 C t1 : R).
Local Notation kappa := (1/(8*(2*J0+4))).
Hypotheses (surface : @is_euclidean_submanifold R n m j S)
  (reg : norm_class GT GN A psi j)
  (kp : 0 < k1) (kk : k <= k1)
  (centre : @aer_inward_signed_centre R n m j q k1 kappa C t1).
Local Notation G := (@aer_inward_weight_constant R m L d M).
Local Notation H0 := ((4*(L+1))^+m*2^+d).
Local Notation limit := (@aer_inward_bulk_constant R m c d G H0 C).
Local Notation price := (@aer_inward_bulk_width R L X0 c).
Variables (d0 r a0 : R).
Local Notation h := (aer_inward_sigma d0).
Local Notation l := (aer_inward_mesh r h L).
Local Notation e := (aer_inward_charge_size L X0 d0).
Local Notation scales := (@aer_inward_bulk_scales R m q L X0 k k1 c
  A0 L1 loss F0 t0 low eta d0 r).
Local Notation control := (@aer_inward_height_control R n m S U Xi D V s B0 d0 r).
Local Notation poly y := (aer_phi d r (s y)).
Local Notation total g e0 := (int V (fun x => r^+2*(a0*poly (F x)*g x)) e0).
Local Notation bulk := (fun y => a0*r^+2*aer_inward_bulk d r h f (s y)).
Local Notation dual := (@aer_inward_bulk_bound R X S s r nu Ha (q%:R:R)).
Local Notation mass := (aer_mass_excess S nu Ha (q%:R:R)).


(** Source for [aer_inward_bulk_estimate]: blueprint eq:in:localscalar,
    eq:in:bulkvariation and eq:in:bulksigned. After the integer
    has been identified, the same cover and variation measure
    serve for the dual and signed estimates. *)
Theorem aer_inward_bulk_estimate (E0 Z0 C1 : R) :
  0 < d0 -> 0 < r -> r <= a1 -> r <= a2 -> r <= L0 ->
  aer_base_metric_bounds A M0 Q r A0 L0 ->
  0 <= a0 -> a0*r^+m = 1 -> enter r -> far r -> scales -> control ->
  @aer_inward_signed_charts R n m S Q psi M0 j k1 r ->
  total tilt E0 -> total ref Z0 -> limit <= C1 ->
  dual bulk (C1*(E0+Z0)) /\
    exists A1, mass bulk A1 /\ aer_bulk_cells q price J0 t1 d0 r E0 Z0 C1 A1.
Proof.
move=> pos rp ra rb rl bounds an one local0 outside margin high charts te tz c0.
have [a [z [sigma [cover var energy cost]]]] :=
  @aer_inward_bulk_count R n m k S U tube Xi D V P W A Q phi psi M0 C0
    geo chart cq qa cm dc dm s rho u B0 ow dist normal d q M f df dp profile
    A0 L0 L1 t0 ap hn law L X0 a1 a2 eta F0 room fn density average
    k1 d0 r a0 pos rp ra rb rl bounds an one local0 outside margin high.
have [hp tiny _ _ [_ small size phys _]] := margin.
have [_ c1 c2 c3 c4] := @aer_inward_bulk_costs R m c d G H0 C C1 c0.
have [_ /andP[cn _]] := @aer_inward_scalar_cost R m k A0 L1 ap hn q.
have large : 1 <= L by apply: (le_trans _ room); rewrite ler1n.
have height x (cx : carrier x) (sx : s (p x) < r^+2) := (high x cx sx).1.
exact (@aer_inward_bundle_bulk R n m k S U tube Xi D V P W A Q phi psi M0 C0
  geo chart cq qa cm dc dm j q k1 J0 C t1 (d0*r) surface reg kp kk
  (ltW (mulr_gt0 pos rp)) small centre r h L d M a z f df rp hp tiny large profile
  cover room s rho u dist normal local0 charts height sigma c var cost outside dp
  a0 price C1 an one cn c1 c2 c3 c4 d0 E0 Z0 e te tz energy size phys).
Qed.
End InwardBulkEstimate.
