(** OpenAI (2026), Lemma 2.5. Apply the scalar criterion
    to one chart of a stationary integral varifold. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarApplication.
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
Variable S : set X.
Variable U : set X.
Variable k : R.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation F := (fun z : L => p (pos z)).
Hypothesis tube : @aer_nearest_tube R n m S U k.

Hypotheses (high : @is_euclidean_submanifold R n m 3 S)
  (mn : (m <= n)%N).

Variable Xi : E -> J.
Variable D : E -> H.
Variable curved : bool.
Hypotheses (tensor : @aer_reference_tensor R n m S Xi)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (flat : curved = false -> forall y, S y -> forall u v, Xi y u v = 0).
Variable V : set L -> \bar R.
Hypotheses (integral : is_local_integral_varifold V)
  (proper : @aer_proper_on_support R n m U V p S).
Variable P : E -> H.
Hypothesis smooth : is_norm_class_one_field N N U p P.
Local Notation count := (@aer_density_count R n m U V p P).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation e := (aer_tube_tilt tube).
Local Notation l := (@aer_tube_weight R n m S U Xi D curved).
Local Notation M := ((2:R)^+m).
Local Notation K := (M*(1+M*k^+2)).
Local Notation nu := (measure_pushforward p (@local_varifold_weight R n m U V)).
Local Notation proj w := (measure_pushforward F (measure_with_density V (real_total_integrand w))).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Variables (W : set X) (A : set Y) (phi : E -> T) (psi : T -> E).
Hypothesis chart : is_norm_coordinate_system GN GT S W A phi psi 2%N.
Variables (C : E -> Hom E T) (M0 : T -> Hom T E).
Hypotheses (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C y))
  (dm : forall x, A x -> has_norm_differential NT N A psi x (M0 x)).
Local Notation outer := [set x : Y | NT x < 4].
Variable Q : set Y.
Hypotheses (cq : compact Q) (qa : Q `<=` A) (oq : outer `<=` Q).
Local Notation B0 := (psi @` Q).
Local Notation Z := (psi @` outer).
Local Notation a := (fun x => Jac (M0 x)).
Local Notation rho := (measure_pushforward (phi : X -> Y) (measure_restrict nu B0)).
Local Notation mu := (measure_pushforward (phi : X -> Y) (measure_restrict Ha B0)).
Local Notation f := (aer_chart_count psi (fun y => fine (count y))).
Hypotheses (ow : open W) (stationary : @allard_local_total_first_variation R n m U V U = 0%E)
  (curv : @aer_tensor_derivative_bound R n S k Xi).
Variables (A0 L0 d B1 t s c b : R).
Local Notation cc := (@aer_scalar_curvature R m k).
Local Notation factor := (aer_scalar_column_factor A0 L0).
Local Notation coef := ((3+cc)*((m%:R+1)*factor)).
Local Notation scaled := (fun x => c * a x).
Local Notation ref := (measure_scale c mu).
Local Notation prj := (measure_scale c rho).
Local Notation eps := (c*b).
Hypotheses (cp : 0 < c) (sp : 0 < s) (sl : s <= L0) (ap : 0 < A0)
  (bounds : aer_scalar_chart_bounds A M0 c s L0)
  (density : forall x, outer x -> A0^-1 <= scaled x <= A0)
  (mass : (proj e Z + proj l Z <= b%:E)%E).

(** Source for [aer_scalar_scaled_divergence]: blueprint lt:scalar.
    Multiply the physical energy by the scale when estimating
    the columns. The reciprocal in the integral then cancels
    the normalisation of projected mass. *)
Lemma aer_scalar_scaled_divergence :
  aer_divergence_inequality prj scaled (coef*eps).
Proof.
have [mr _ _ _] := aer_projected_coordinates integral proper smooth chart cq qa.
have ln := le_trans (ltW sp) sl.
have fn := (aer_scalar_column_factor_bound ap ln).2.2.
have size := aer_scalar_frame_estimate chart cm dc dm cp sp sl ap bounds density.
have div := aer_scalar_divergence high mn tensor dh flat integral proper smooth
  chart cm dc dm cq qa oq ow stationary curv (mulr_ge0 (ltW cp) fn) size mass.
have eq : coef*eps = (3+cc)*((m%:R+1)*(c*factor))*b.
  by rewrite (mulrA coef c b) -(mulrA (3+cc) _ c)
    -(mulrA (m%:R+1) factor c) (mulrC factor c).
rewrite eq.
exact (aer_scalar_scale_divergence cp mr div).
Qed.

(** Source for [aer_scalar_application]: blueprint lt:scalar.
    The reference identity, area comparison and divergence
    inequality now hold for the same two measures. *)
Theorem aer_scalar_application :
  aer_scalar_law m A0 coef K d B1 t -> 0 <= b -> eps <= t ->
  exists (mp : is_measure prj) (rp : is_radon_measure prj)
    (mr : is_measure ref) (rr : is_radon_measure ref) (w : R) (q : nat),
    aer_ball_selection scaled mp rp mr rr (fun x => count (psi x)) A0 d eps B1 K w q.
Proof.
move=> law bn small.
have [mr _ fr rr] := aer_projected_coordinates integral proper smooth chart cq qa.
have [mp rp] := aer_scalar_scale_radon cp mr rr fr.
have [mm rm reference recip] := aer_scaled_reference chart cq qa cm dc dm cp oq.
have area := aer_projected_area high mn tensor dh flat integral proper smooth
  chart cm dc dm cq qa oq mass.
have cmp := aer_scalar_scale_area cp mr area.
have [off ints] := aer_projected_chart_count S V P psi.
exists mp,rp,mm,rm.
apply: (law f prj ref mp rp mm rm scaled eps (fun x => count (psi x))
  (mulr_ge0 (ltW cp) bn) small off ints density recip reference cmp aer_scalar_scaled_divergence).
- move=> G q go.
  exact (aer_projected_exception tube high mn tensor dh flat integral proper smooth chart cq qa c q go).
move=> q.
have sub : [set x : Y | NT x < 2] `<=` outer.
  by move=> x nx; apply: (lt_trans nx); rewrite ltr_nat.
exact (aer_projected_majority tube high mn tensor dh flat integral proper smooth chart cq qa c q sub).
Qed.
End ScalarApplication.
