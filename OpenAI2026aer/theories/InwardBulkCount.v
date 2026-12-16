(** OpenAI (2026), Lemma 8.1. The integer and the two local bounds on a common cover. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardBulkCount.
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


(** Source for [aer_inward_average_law]: blueprint eq:in:localscalar.
    The normalised average has reference integral one and
    projected integral within one quarter of the multiplicity. *)
Definition aer_inward_average_law :=
  forall r a, 0 < r <= a2 -> a*r^+m = 1 -> enter r -> far r ->
    (forall x, carrier x -> s (p x) < r^+2 -> N (x-p x) <= eta*r) ->
    exists (g : X -> R) (b : R),
      test r g /\ (forall y, S y -> g y <> 0 -> s y <= (r/2)^+2) /\
      (forall y, S y -> `|g y| <= F0*a) /\
      int nu g b /\ area g 1 /\ `|b-q%:R| <= 1/4.

Hypotheses (room : 20 <= L) (fn : 0 <= F0)
  (density : @aer_inward_density_law R n m k S U tube Xi D V Q psi s B0 L X0 a1)
  (average : aer_inward_average_law).
Variables (k1 d0 r a0 : R).
Local Notation h := (aer_inward_sigma d0).
Local Notation l := (aer_inward_mesh r h L).
Local Notation t := (aer_inward_interior r h).
Local Notation e := (aer_inward_charge_size L X0 d0).
Local Notation outer y := (patch y (4*(5* l))).
Local Notation scales := (@aer_inward_bulk_scales R m q L X0 k k1 c
  A0 L1 loss F0 t0 low eta d0 r).
Local Notation control := (@aer_inward_height_control R n m S U Xi D V s B0 d0 r).

(** Source for [aer_inward_bulk_count]: blueprint eq:in:localdensity
    and eq:in:localscalar. Select the centres, apply Caccioppoli
    on each enlarged cell, and identify the common integer by
    the fixed average. *)
Theorem aer_inward_bulk_count :
  0 < d0 -> 0 < r -> r <= a1 -> r <= a2 -> r <= L0 ->
  aer_base_metric_bounds A M0 Q r A0 L0 ->
  0 <= a0 -> a0*r^+m = 1 -> enter r -> far r -> scales -> control ->
  exists (a : nat) (z : 'I_a -> Y) (sigma : set Y -> \bar R),
    [ /\ aer_inward_cover r t l L z,
      aer_chart_variation S V Q phi psi q sigma,
      (forall i, (tau (outer (z i)) <= (e* l^+m)%:E)%E) &
      forall i, (sigma (ob (z i) (5* l)) <= c%:E*tau (outer (z i)))%E ].
Proof.
move=> pos rp ra rb rl bounds an one local0 outside
  [hp tiny close narrow [thin _ _ _ [small gap absorb]]] high.
have large : 1 <= L by apply: (le_trans _ room); rewrite ler1n.
have [/andP[lp lr] /andP[lo hi] _ _] := @aer_inward_mesh_size R r h L rp hp tiny large.
have margin : 0 <= t <= r by rewrite hi andbT; exact (le_trans (divr_ge0 (ltW rp) (ler0n R 2)) lo).
have [a [z cover]] := @aer_inward_cover_exists R m l lp r t L margin (le_trans ler01 large) lr.
have energy i := @density d0 r pos (andb_true_intro (conj rp ra)) hp tiny close thin
  local0 high (z i) (aer_inward_cover_range cover i).
have near x (cx : carrier x) (sx : s (p x) < r^+2) : N (x-p x) <= eta*r.
  exact (le_trans (@high x cx sx).1 (ler_wpM2r (ltW rp) narrow)).
have [g [b [cg [active [cap [ig [rg eqn]]]]]]] :=
  @average r a0 (andb_true_intro (conj rp rb)) one local0 outside near.
have [_ [sigma [var price]]] := @aer_inward_chosen R n m k A0 L0 S U tube Xi D true V P
  W A Q phi psi M0 C0 geo chart cq qa cm dc dm L1 t0 r h L ow rl bounds law ap hn
  e a z rp hp tiny large room cover small gap energy s rho u dist normal outside local0
  d M f df dp profile q a0 F0 b g an one fn cg active cap ig rg eqn absorb.
by exists a,z,sigma; split.
Qed.
End InwardBulkCount.
