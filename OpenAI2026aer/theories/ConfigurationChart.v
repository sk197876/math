(** OpenAI (2026), Lemma 2.7. The majority configuration
    on a ball in the reference chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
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
From OpenAI2026aer Require Import ProjectedArea FibreEntries DensityEntries WeightedFormula.

From Federer Require Import EuclideanLebesgueDimensions BorelFiniteRealProduct
  SummableRealFunctionUP.
From OpenAI2026aer Require Import WeightedChart ScalarReciprocal ScaledPatch.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact MeasureIntegralUniqueness.
From Allard Require Import AllardLocalFirstVariation.
From OpenAI2026aer Require Import LiftCurvature RealIntegrals CountGradient BundleCut
  PotentialProfile ScalarFrame ScalarField ScalarTrace ScalarCurvature ScalarMetric
  ScalarFactors WeightedDivision MultiplierBounds MultiplierLength MultiplierVariation
  GradientRow GradientData CountAction CountPotential CountUniform PotentialWeakSum
  MultiplierScale MultiplierGradient MultiplierOscillation.
From Federer Require Import MeasureScaleIntegral.
From Allard Require Import AllardSliceProfile.
From OpenAI2026aer Require Import HeightFrame HeightComposition SmoothHalfline
  FibrePositions FibreOscillation TransitionWidth ScalarVolume RankConcentration FibreMatching FibreSelection ScalarOrder.

From Federer Require Import EuclideanBallVolume RegularMeasureUP MeasureFiniteUnionBound.
From OpenAI2026aer Require Import FibreTests MajoritySelection MajorityVolume
  ScalarSelection ListMatching ConfigurationConstants.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationChart.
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
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation lift := (aer_chart_lift phi psi Q).
Variables (c A0 : R).
Hypotheses (cp : 0 < c) (ap : 0 < A0)
  (density : forall x, outer x -> A0^-1 <= c*a x <= A0).
Local Notation bor g := (is_borel_function (g : Y -> line)).
Local Notation off g := (forall x, ~ outer x -> g x = 0).
Hypotheses (ow : open W) (stationary : @allard_local_total_first_variation R n m U V U = 0%E)
  (curv : @aer_tensor_derivative_bound R n S k Xi).
Variables (s L0 b B1 : R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation e := (aer_tube_tilt tube).
Local Notation l := (@aer_tube_weight R n m S U Xi D curved).
Hypotheses (sp : 0 < s) (sl : s <= L0)
  (bounds : aer_scalar_chart_bounds A M0 c s L0)
  (mass : (nu Z <= B1%:E)%E)
  (defect : (proj e Z + proj l Z <= b%:E)%E).
Local Notation M := ((2:R)^+m).
Local Notation cc := (@aer_scalar_curvature R m k).
Local Notation cost := (M*(1+M*k^+2)+3+cc).
Local Notation factor := (aer_scalar_column_factor A0 L0).
Local Notation big := ((m%:R+1)*(c*factor)+c*A0).
Local Notation len := (c*s*(A0*L0)).
Local Notation sm g := (summable_real_functions vol g).
Variables (M1 d : R).
Hypotheses (mp : 0 <= M1) (dn : 0 <= d) (mb : c*B1 <= M1) (eb : c*b <= d).
Local Notation coef := (cost*((m%:R+1)*factor+A0)+2*(A0*L0)*(1+M1)).
Variables (j q : nat) (xs : T -> 'I_q -> X).
Hypothesis entries : aer_fibre_positions S V P psi xs.
Local Notation A1 := (R_n R j).
Local Notation hJ := (@euclidean_inner_productP R j).
Local Notation N1 := (inner_norm hJ).
Local Notation scaled := (measure_scale c mu).
Local Notation inner := [set x : Y | NT x < 2].
Local Notation good := [set x : Y | NT x < 2 /\ count (psi x) = (q%:R)%:E].
Variables (g : E -> A1) (Y0 : E -> Hom E A1) (C0 : R).
Hypotheses (cn : 0 <= C0)
  (dy : is_norm_class_one_field N N1 U g Y0)
  (hg : aer_horizontal_height tube Z curved Xi D Y0 C0).
Local Notation heights := (fun x i => g (xs x i)).
Variables (B3 delta K0 t0 : R).
Local Notation ball := [set x : Y | NT x < 1].
Local Notation fail := [set x : Y | count (psi x) <> (q%:R)%:E].
Hypotheses (pick : aer_configuration_law m j q k A0 L0 M1 C0 B3 delta K0 t0)
  (small : d <= t0) (few : (scaled (inner `&` fail) <= (A0*(2*(B3*d)))%:E)%E).

(** Source for [aer_configuration_chart]: blueprint lt:config,
    majority assertion. The exceptional set includes every
    fibre on which the count differs from q. *)
Theorem aer_configuration_chart :
  exists (v : R) (x : Y), [ /\ scaled ball = v%:E, ball x,
    count (psi x) = (q%:R)%:E &
    (scaled (ball `&` [set y | ~ (count (psi y) = (q%:R)%:E /\
      aer_matches (heights y) (heights x) (K0*s*Num.sqrt d)%R)]) <= (delta*v)%:E)%E ].
Proof.
destruct pick as [L1 [J0 [B2 [T0 [lp jp bn law [tp cut sel]]]]]].
have [mm rm ref0 _] := aer_scaled_reference chart cq qa cm dc dm cp oq.
have [reg [v [vol0 lower]]] := aer_majority_volume mm rm ref0 ap density.
have sub : ball `<=` inner by move=> y uy; apply: (lt_trans uy); rewrite ltr1n.
have small0 : (scaled (ball `&` ~` good) <= (2*A0*B3*d)%:E)%E.
  rewrite (_ : 2*A0*B3*d = A0*(2*(B3*d))); last by ring.
  apply: (le_trans _ few); apply: (measure_mono mm)=> y [uy ng].
  have iy := sub y uy; split=> // eq; apply: ng; by split.
have tests := aer_fibre_tests high mn tensor dh flat integral proper smooth
  chart cm dc dm cq qa oq cp ap density ow stationary curv sp sl bounds mass defect
  mp dn mb eb entries cn (ltW lp) dy hg law tp cut jp bn.
have chosen := sel Y scaled ball good heights d s v mm reg vol0 lower dn small small0 tests.
destruct chosen as [x [[bx [_ hit]] bad]].
exists v,x; split=> //.
apply: (le_trans _ bad); apply: (measure_mono mm)=> y [by' no].
split; first exact by'.
move=> [[_ eq] same]; exact (no (conj eq same)).
Qed.
End ConfigurationChart.
