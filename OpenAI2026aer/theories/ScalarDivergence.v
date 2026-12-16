(** OpenAI (2026), Lemma 2.5. Apply stationarity to the
    tangent field determined by a scalar test. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarDivergence.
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
Variables (L0 b : R).
Hypotheses (ln : 0 <= L0) (size : aer_scalar_frame_bounds A M0 L0)
  (mass : (proj e Z + proj l Z <= b%:E)%E).
Local Notation cc := (@aer_scalar_curvature R m k).
Local Notation coef := ((3+cc)*((m%:R+1)*L0)).

(** Source for [aer_scalar_divergence]: blueprint lt:scalar,
    estimate preceding the application of the area comparison
    to a partial derivative. Use physical masses before scaling. *)
Theorem aer_scalar_divergence : aer_divergence_inequality rho a (coef*b).
Proof.
move=> i g u s H0 small test.
pose B1 := @metric_closed_ball R Y 0 s.
have inside : B1 `<=` outer := aer_scalar_test_inside small.
have oa := subset_trans oq qa.
have ka := subset_trans inside oa.
have cb := aer_chart_compact_image chart (@euclidean_closed_metric_ball_compact R m 0 s) ka.
have ks : psi @` B1 `<=` S.
  by move=> _ [x bx <-]; exact (norm_coordinate_backward_membership chart (ka x bx)).1.
have kz : psi @` B1 `<=` Z by move=> _ [x bx <-]; exists x=> //; exact (inside x bx).
have data := aer_scalar_tangent_test chart cm dc dm ln size test i (aer_tube_manifold tube)
  ow oa small qa oq.
destruct data as [v [Dv [dv off tang bd trc]]].
have hn := mulr_ge0 (mulr_ge0 (addr_ge0 (ler0n R m) ler01) ln) (aer_test_constant test).
have cmp := aer_scalar_variation tensor integral.1 stationary proper cb ks dv off
  high dh tang mn curv flat smooth hn (fun y by' => (bd y by').2)
    (fun y by' => (bd y by').1) kz mass.
destruct cmp as [z [zi highz]].
exists z; split; last by rewrite mulrAC -(mulrA (3+cc) _ H0); exact highz.
have q := aer_chart_compact_image chart cq qa.
have mb := aer_projected_base_measurable integral smooth
  (closed_borel_set (compact_closed (@metric_hausdorff R X) q)).
have mr : is_measure nu := measure_pushforward_is_measure F integral.1.1.
pose h x := u i x / a x.
apply: (aer_chart_lift_integral mr mb).
apply: (@aer_real_pushforward R L V integral.1.1 X F (aer_chart_lift phi psi Q h) z).
have eq z0 := trc (F z0) (@aer_tube_range R n m S U k tube (pos z0) (set_valP z0)).
by rewrite -(funext eq).
Qed.
End ScalarDivergence.
