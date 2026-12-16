(** OpenAI (2026), Lemma 2.7. Transfer weighted fibre tests
    through the reference chart. *)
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
From OpenAI2026aer Require Import ProjectedArea FibreEntries DensityEntries WeightedFormula.

From Federer Require Import EuclideanLebesgueDimensions.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedChart.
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

Hypothesis mn : (m <= n)%N.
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
Variable u : X -> line.
Hypotheses (bu : is_borel_function u) (unit : forall x, 0 <= u x <= 1).
Local Notation N0 := (@aer_density_weighted_count R n m U V p P u).
Local Notation f := (aer_chart_count psi (fun y => fine (N0 y))).
Local Notation Jp z := (@image_bundle_jacobian R n m P (inc z)).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation lift := (aer_chart_lift phi psi Q).

(** Source for [aer_weighted_chart_nonnegative]: blueprint
    lt:config. The real representative is zero on infinite
    fibres and off the working ball. *)
Lemma aer_weighted_chart_nonnegative x : 0 <= f x.
Proof.
case: (pselect (outer x))=> ux; last by rewrite (aer_chart_count_off psi _ ux).
rewrite (aer_chart_count_on psi _ ux); apply: fine_ge0.
exact: (andP (aer_density_entries_bound V p P (psi x) (fun y => (andP (unit y)).2))).1.
Qed.

(** Source for [aer_weighted_chart_test]: blueprint lt:config,
    eq:lt:multiplier-oscillation. Keep the projection Jacobian
    in the integral on the bundle. *)
Theorem aer_weighted_chart_test (g : T -> R) (H0 : R) :
  is_borel_function (g : Y -> line) -> 0 <= H0 ->
  (forall x, `|g x| <= H0) -> (forall x, ~ outer x -> g x = 0) ->
  exists b : R, int V (fun z => lift g (F z) * (u (pos z)*Jp z)) b /\
    int vol (fun x => g x * a x * f x) b.
Proof.
move=> bg hn bound off.
have [lg lo] := aer_chart_lift_support chart qa hn bound off.
have bl := aer_chart_lift_borel chart cq qa bg.
have cb := aer_chart_compact_image chart cq qa.
have bs := @aer_projected_patch R n m S W A phi psi chart Q qa.
have bb := closed_borel_set (compact_closed (@metric_hausdorff R X) cb).
have finite := @aer_projected_mass_finite R n m U V integral.1 p S B0 B0 proper
  cb bs (@subset_refl X B0).
have bo y (no : ~ B0 y) : lift g y = 0 := aer_chart_lift_off phi g no.
have [var [c [A0 [posc inside measurable rect expansion]]]] := integral.
have sheets : aer_sheets V A0 c by constructor.
have m0 : 0 < (2:R)^+m by rewrite exprn_gt0.
have jb z := (andP (@aer_nearest_weight_bound R n m U S k mn tube P smooth z)).2.
have maps := @aer_tube_range R n m S U k tube.
have [b [vi hi]] := aer_weighted_signed_area var (aer_tube_open tube) smooth
  mn sheets bu unit m0 jb maps proper bb finite hn bl lg bo.
exists b; split=> //.
apply: (aer_chart_count_test chart cq qa cm dc dm oq off).
apply: (@real_subset_integral_total R X Ha S _ (fun y => lift g y * fine (N0 y))
  _ (fun _ _ => erefl) _).2 hi.
by move=> y sy; rewrite (bo y (fun by' => sy (bs y by'))) mul0r.
Qed.
End WeightedChart.
