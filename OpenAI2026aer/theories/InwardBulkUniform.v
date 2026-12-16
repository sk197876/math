(** OpenAI (2026), Lemma 8.1. The constants for all sufficiently small scales. *)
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
From Federer Require Import EuclideanBallVolume MeasureSubsetIntegral MetricDensities.
From OpenAI2026aer Require Import InwardBulkCount InwardBundleBulk InwardCellCharts
  InwardSignedCentre CollarConclusion.
From OpenAI2026aer Require Import InwardBulkEstimate InwardMetric.
From Federer Require Import PartialFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardBulkUniform.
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
Local Notation enter r := (forall x, NT x < r -> Q x).
Local Notation far r := (forall y, S y -> ~ W y -> r^+2 <= s y).
Variables (j : nat) (k1 J0 C t1 : R).
Local Notation kappa := (1/(8*(2*J0+4))).
Hypotheses (surface : @is_euclidean_submanifold R n m j S)
  (reg : norm_class GT GN A psi j)
  (kp : 0 < k1) (kk : k <= k1)
  (centre : @aer_inward_signed_centre R n m j q k1 kappa C t1).
Hypotheses (mn : (0 < m <= n)%N) (qp : (0 < q)%N)
  (origin : A 0) (ub : U (psi 0)) (bn : 0 <= B0)
  (den : partial_function_graph (metric_density m weight) (psi 0) (q%:R:R)%:E).
Local Notation control := (@aer_inward_height_control R n m S U Xi D V s B0).
Local Notation charts := (@aer_inward_signed_charts R n m S Q psi M0 j k1).
Local Notation poly r y := (aer_phi d r (s y)).
Local Notation total r a0 g e0 := (int V (fun x => r^+2*(a0*poly r (F x)*g x)) e0).
Local Notation bulk r a0 d0 := (fun y => a0*r^+2*aer_inward_bulk d r (aer_inward_sigma d0) f (s y)).
Local Notation dual r := (@aer_inward_bulk_bound R X S s r nu Ha (q%:R:R)).
Local Notation mass := (aer_mass_excess S nu Ha (q%:R:R)).


(** Source for [aer_inward_bulk_uniform]: blueprint eq:in:localscalar,
    eq:in:bulkvariation and eq:in:bulksigned. Choose all constants
    before the radius and the relative height. The choice of
    the constant in the final estimate may be increased to
    include the thin part. *)
Theorem aer_inward_bulk_uniform :
  exists r0 delta B1 C1,
    [ /\ 0 < r0 <= 1, 0 < delta, 2 <= B1, 1 <= C1 &
      forall d0 r a0 E0 Z0 C2,
        0 < d0 <= delta -> d0 <= 1 -> 0 < r <= r0 ->
        0 <= a0 -> a0*r^+m = 1 -> enter r -> far r ->
        control d0 r -> charts r -> total r a0 tilt E0 -> total r a0 ref Z0 -> C1 <= C2 ->
        dual r (bulk r a0 d0) (C2*(E0+Z0)) /\
          exists A1, mass (bulk r a0 d0) A1 /\ aer_bulk_cells q B1 J0 t1 d0 r E0 Z0 C2 A1 ].
Proof.
have [_ [_ [_ [_ [_ [integral [_ [proper smooth]]]]]]]] := geo.
have [A0 [L0 [aa ll metric]]] := aer_inward_base_metric chart cm dc dm cq qa.
have ap := lt_le_trans ltr01 aa.
have lp := lt_le_trans ltr01 ll.
have [L1 [t0 [hn tp law]]] := aer_patch_count_constants mn (aer_tube_curvature tube) ap lp.
have [L [X0 [a1 [room xn p1 density]]]] :=
  @aer_inward_density_constants R n m k S U tube Xi D V P W A Q phi psi geo chart cq qa
    s rho u B0 (andP mn).2 origin ub dist normal f df M profile bn.
have large : 1 <= L by apply: (le_trans _ room); rewrite ler1n.
have q1 : (1:R) <= q%:R by rewrite ler1n.
have [a2 [eta [F0 [p2 ep fp avg]]]] :=
  @aer_inward_fixed_average R m n S W A phi psi chart C0 M0 cm dc dm U s rho u
    dist normal origin k q%:R tube V den Q P ow cq qa integral proper smooth f df M profile q1.
pose factor := (2:R)^+m.
pose c := factor*(1+factor*k^+2)+A0*((8+4*q%:R)*L1).
pose loss := @aer_inward_scalar_constant R m k A0 L1.
pose low := A0^-1*euclidean_unit_ball_volume R m.
have vp : 0 < low by rewrite /low mulr_gt0 ?invr_gt0 //; exact (euclidean_unit_ball_volumeE R m).2.
have [delta [small limit]] := @aer_inward_bulk_threshold R m q L X0 k k1 c
  A0 L1 loss F0 t0 low eta large xn kp kk tp vp ep.
pose G := @aer_inward_weight_constant R m L d M.
pose H0 := (4*(L+1))^+m*2^+d.
exists (Num.min 1 (Num.min a1 a2)),delta,(@aer_inward_bulk_width R L X0 c),
  (@aer_inward_bulk_constant R m c d G H0 C).
split=> //.
- by rewrite !lt_min ltr01 p1 p2 ge_min lexx.
- by rewrite /aer_inward_bulk_width le_max lexx.
- by rewrite /aer_inward_bulk_constant le_max lexx.
move=> d0 r a0 E0 Z0 C2 dr d1 /andP[rp close] an one local0 outside high frame te tz c2.
rewrite !le_min in close; move/andP: close=> [r1 /andP[ra rb]].
have margin := limit d0 r dr d1 (andb_true_intro (conj rp r1)).
exact (@aer_inward_bulk_estimate R n m k S U tube Xi D V P W A Q phi psi M0 C0
  geo chart cq qa cm dc dm s rho u B0 ow dist normal d q M f df dp profile
  A0 L0 L1 t0 ap hn law L X0 a1 a2 eta F0 room (ltW fp) density avg
  j k1 J0 C t1 surface reg kp kk centre d0 r a0 E0 Z0 C2 (andP dr).1 rp ra rb
  (le_trans r1 ll) (metric r r1) an one local0 outside margin high frame te tz c2).
Qed.
End InwardBulkUniform.
