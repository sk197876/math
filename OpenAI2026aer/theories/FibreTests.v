(** OpenAI (2026), Lemma 2.7. Uniform estimates for the
    one-sided tests in the selection argument. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FibreFactor.
Variables (R : realType) (m : nat) (k A0 L0 M1 B2 : R).
Local Notation M := ((2:R)^+m).
Local Notation cc := (@aer_scalar_curvature R m k).
Local Notation cost := (M*(1+M*k^+2)+3+cc).
Local Notation factor := (aer_scalar_column_factor A0 L0).
Local Notation coef := (cost*((m%:R+1)*factor+A0)+2*(A0*L0)*(1+M1)).

(** Source for [aer_fibre_factor]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The level for the weak
    estimate in the second proof of finite selection is 1/4. *)
Definition aer_fibre_factor := A0*(B2*coef)/(1/4).

(** Source for [aer_fibre_factor_nonnegative]: blueprint
    eq:lt:multiplier-oscillation. *)
Lemma aer_fibre_factor_nonnegative :
  0 <= k -> 0 < A0 -> 0 <= L0 -> 0 <= M1 -> 0 <= B2 -> 0 <= aer_fibre_factor.
Proof.
move=> kn ap ln mp bn.
have an := ltW ap.
have cn := @aer_scalar_curvature_nonnegative R m k kn.
have m0 : 0 <= M by rewrite exprn_ge0.
have c0 : 0 <= cost := addr_ge0 (addr_ge0
  (mulr_ge0 m0 (addr_ge0 ler01 (mulr_ge0 m0 (sqr_ge0 k)))) (ler0n _ 3)) cn.
have g0 := addr_ge0 (ler0n R m) ler01.
have f0 := (aer_scalar_column_factor_bound ap ln).2.2.
have d0 := mulr_ge0 an ln.
have pos := addr_ge0 (mulr_ge0 c0 (addr_ge0 (mulr_ge0 g0 f0) an))
  (mulr_ge0 (mulr_ge0 (ler0n R 2) d0) (addr_ge0 ler01 mp)).
exact (divr_ge0 (mulr_ge0 an (mulr_ge0 bn pos)) (divr_ge0 ler01 (ler0n R 4))).
Qed.
End FibreFactor.

Section FibreTests.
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
Variables (g : E -> A1) (Y0 : E -> Hom E A1) (C0 L1 B2 : R).
Hypotheses (cn : 0 <= C0) (ln : 0 <= L1)
  (dy : is_norm_class_one_field N N1 U g Y0)
  (hg : aer_horizontal_height tube Z curved Xi D Y0 C0)
  (law : aer_multiplier_law m B2).
Local Notation heights := (fun x i => g (xs x i)).
Variables (T0 J0 : R).
Hypotheses (tp : 0 < T0) (cut : aer_smooth_halfline T0) (jp : 0 < J0)
  (bn : 0 <= B2).
Local Notation G := (aer_fibre_factor m k A0 L0 M1 B2).
Local Notation width := (J0*s*Num.sqrt d).
Local Notation error := (G*(d+T0*L1*C0/J0)).

(** Source for [aer_fibre_tests]: blueprint lt:config,
    second proof of finite selection. Keep the exceptional
    volume fixed as the transition width decreases. *)
Theorem aer_fibre_tests : aer_linear_tests scaled good heights L1 error width.
Proof.
move=> l0 bd t h hp.
have wn := mulr_ge0 (mulr_ge0 (ltW jp) (ltW sp)) (sqrtr_ge0 d).
have wp : 0 < width+h by apply: (lt_le_trans hp); rewrite lerDr.
have [f [df [half sf bound]]] := @cut t (width+h) wp.
have [unit _ _] := half.
have tn := divr_ge0 (ltW tp) (ltW wp).
have [a0 est] := aer_fibre_oscillation high mn tensor dh flat integral proper smooth
  chart cm dc dm cq qa oq cp ap density ow stationary curv sp sl bounds mass defect
  mp dn mb eb entries cn ln dy hg law bd sf unit tn bound.
exists f,a0; split=> //.
apply: (le_trans est); rewrite lee_fin.
have gn := @aer_fibre_factor_nonnegative R m k A0 L0 M1 B2
  (aer_tube_curvature tube) ap (le_trans (ltW sp) sl) mp bn.
have le := aer_transition_width d (ltW tp) ln cn (ltW sp) jp hp.
apply: (le_trans _ (ler_wpM2l gn (lerD (lexx d) le))).
by rewrite /aer_fibre_factor le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End FibreTests.
