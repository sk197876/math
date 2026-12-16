(** OpenAI (2026), Lemma 2.5. Scalar mass and selection
    of the integer in scaled coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightProjectorPairings.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral.

From Federer Require Import MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic.
From Allard Require Import AllardLocalVarifolds AllardCompactnessStatement.
From OpenAI2026aer Require Import LocalArea FibreCount ImageComparison.
From OpenAI2026aer Require Import ReferenceWeight TubeComparison.
From Federer Require Import MeasureIntegralAlmostEquality RealSubsetIntegralGraph MeasureSubsetIntegral
  PartialZeroExtension MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  MeasureBasic CompactMaximum SubmanifoldBorel StieltjesDaniellIntegral
  PartialFunctionUP MeasureRestriction BorelFamilyBasic BorelFunctionBasic.
From OpenAI2026aer Require Import DensityCount CountAgreement TubeDensityArea.

From Federer Require Import PushforwardMeasurableSets.
From OpenAI2026aer Require Import WeightedImage DensityComparison.
From OpenAI2026aer Require Import ScalarError.
From Federer Require Import RealNormUP NormMetric EuclideanHomOperator
  EuclideanLinearJacobian NormCoordinateSystemUP InnerNormInequalities
  BorelRegularMeasureUP RadonMeasureUP EuclideanDistributionMeasureContext.
From OpenAI2026aer Require Import CoordinateGradient CoordinateTest CompactCoordinates
  ReferenceArea ChartPullback ChartCount ScalarArea ScalarTests ProjectedRadon ProjectedComparison.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact.
From Allard Require Import AllardLocalFirstVariation.
From OpenAI2026aer Require Import LiftCurvature RealIntegrals CountGradient
  PotentialProfile ScalarFrame ScalarField ScalarTrace ScalarCurvature ScalarVariation.

From Federer Require Import MeasureScaleIntegral.
From OpenAI2026aer Require Import ScalarFactors ScalarMetric ScalarDivergence
  ProjectedArea ProjectedValue ScalarScale ScaledPatch ScalarSelection ScalarLaw.

From OpenAI2026aer Require Import ScalarApplication.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarMass.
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
Variables (k A0 L0 d : R).
Local Notation M := ((2:R)^+m).
Local Notation K := (M*(1+M*k^+2)).
Local Notation cc := (@aer_scalar_curvature R m k).
Local Notation factor := (aer_scalar_column_factor A0 L0).
Local Notation coef := ((3+cc)*((m%:R+1)*factor)).
Local Notation outer := [set x : Y | NT x < 4].
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation R0 s := ((s^+m)^-1).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).

(** Source for [aer_scalar_radius_mass]: blueprint eq:st:scaled-measures.
    Convert a bound in working units into a bound for the
    physical masses on the open chart image. *)
Lemma aer_scalar_radius_mass (s eps : R) (u v : \bar R) :
  0 < s -> 0 <= eps -> (((R0 s)%:E * (u+v)) <= eps%:E)%E ->
  exists b : R, [ /\ 0 <= b, (u+v <= b%:E)%E & R0 s * b = eps ].
Proof.
move=> sp en hi.
have rp := exprn_gt0 m sp.
exists (s^+m*eps); split; first exact (mulr_ge0 (ltW rp) en).
- have rn : (0 <= (s^+m)%:E)%E by rewrite lee_fin ltW.
  have bd := lee_wpmul2l rn hi.
  by rewrite muleA -!EFinM (mulfV (lt0r_neq0 rp)) mul1e in bd.
by rewrite mulrA (mulVf (lt0r_neq0 rp)) mul1r.
Qed.
(** Source for [aer_lemma_2_5]: blueprint lt:scalar,
    eq:lt:count-area, eq:lt:scalar-mass and eq:st:scaled-measures.
    The parametrisation includes the translation of the centre
    and the change of length unit. Use the actual tilt, reference
    weight and extended count. Finiteness of the projected mass
    on compact patches follows from properness on the support. *)
Theorem aer_lemma_2_5 :
  (0 < m <= n)%N -> 0 <= k -> 0 < A0 -> 0 < L0 -> 0 < d -> d < 1/2 ->
  exists B1 t : R, [ /\ 0 <= B1, 0 < t,
    (forall H1 L1 : R, exists t1 : R, 0 < t1 /\ t1 <= t /\
      forall eps, 0 <= eps -> eps <= t1 -> K*eps*H1+B1*eps*L1 <= 1/4) &
    forall (S U : set X) (tube : @aer_nearest_tube R n m S U k)
      (Xi : E -> J) (D : E -> H) (curved : bool)
      (V : set (bundle U) -> \bar R) (P : E -> H)
      (W : set X) (A : set Y) (phi : E -> T) (psi : T -> E)
      (C : E -> Hom E T) (M0 : T -> Hom T E) (Q : set Y) (s eps : R),
    @is_euclidean_submanifold R n m 3 S ->
    @aer_reference_tensor R n m S Xi ->
    @aer_tangential_derivative R n m S (aer_mean_field Xi) D ->
    (curved = false -> forall y, S y -> forall u v, Xi y u v = 0) ->
    @aer_tensor_derivative_bound R n S k Xi ->
    is_local_integral_varifold V ->
    @allard_local_total_first_variation R n m U V U = 0%E ->
    @aer_proper_on_support R n m U V (point S) S ->
    is_norm_class_one_field N N U (point S) P ->
    is_norm_coordinate_system GN GT S W A phi psi 2%N ->
    norm_class GT GO A M0 1%N ->
    (forall y, W y -> has_norm_differential N NT W phi y (C y)) ->
    (forall x, A x -> has_norm_differential NT N A psi x (M0 x)) ->
    compact Q -> Q `<=` A -> outer `<=` Q -> open W ->
    0 < s -> s <= L0 -> aer_scalar_chart_bounds A M0 (R0 s) s L0 ->
    (forall x, outer x -> A0^-1 <= R0 s * Jac (M0 x) <= A0) ->
    0 <= eps -> eps <= t ->
    let F := (fun z : bundle U => point S (pt (set_val z))) in
    let proj := (fun w : bundle U -> R =>
      measure_pushforward F (measure_with_density V (real_total_integrand w))) in
    let Z := psi @` outer in
    ((R0 s)%:E * (proj (aer_tube_tilt tube) Z +
      proj (@aer_tube_weight R n m S U Xi D curved) Z) <= eps%:E)%E ->
    let loc := (fun r : set X -> \bar R =>
      measure_scale (R0 s) (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q)))) in
    let nu := loc (measure_pushforward (point S) (@local_varifold_weight R n m U V)) in
    let mu := loc Ha in
    exists (mp : is_measure nu) (rp : is_radon_measure nu)
      (mr : is_measure mu) (rr : is_radon_measure mu) (w : R) (q : nat),
      aer_ball_selection (fun x => R0 s * Jac (M0 x)) mp rp mr rr
        (fun x => @aer_density_count R n m U V (point S) P (psi x)) A0 d eps B1 K w q ].
Proof.
move=> /andP [mp mn] kn ap lp dp dh.
have fn := (aer_scalar_column_factor_bound ap (ltW lp)).2.2.
have cn := @aer_scalar_curvature_nonnegative R m k kn.
have dn := mulr_ge0 (addr_ge0 (ler0n R 3) cn)
  (mulr_ge0 (addr_ge0 (ler0n R m) ler01) fn).
have nn := exprn_ge0 m (ler0n R 2).
have jn := mulr_ge0 nn (addr_ge0 ler01 (mulr_ge0 nn (sqr_ge0 k))).
have data := @aer_scalar_law_exists R m A0 coef K d mp ap dn jn dp dh.
destruct data as [B1 [t [bn tp extra law]]].
exists B1,t; split=> //.
move=> S U tube Xi D curved V P W A phi psi C M0 Q s eps
  high tensor der flat curv integral stationary proper smooth chart cm dc dm
  cq qa oq ow sp sl bounds density en small F proj Z mass loc nu mu.
have cp : 0 < R0 s by rewrite invr_gt0 exprn_gt0.
have [b [b0 bd eq]] := aer_scalar_radius_mass sp en mass.
have et : R0 s * b <= t by rewrite eq.
rewrite -eq.
exact (aer_scalar_application high mn tensor der flat integral proper smooth chart
  cm dc dm cq qa oq ow stationary curv cp sp sl ap bounds density bd law b0 et).
Qed.
End ScalarMass.
