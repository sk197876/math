(** OpenAI (2026), Lemma 2.7. Remove the chart volume factor
    in the integral of a weighted count. *)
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

From Federer Require Import EuclideanLebesgueDimensions BorelFiniteRealProduct
  SummableRealFunctionUP.
From OpenAI2026aer Require Import WeightedChart ScalarReciprocal ScaledPatch.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedDivision.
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
Variables (c A0 : R).
Hypotheses (cp : 0 < c) (ap : 0 < A0)
  (density : forall x, outer x -> A0^-1 <= c*a x <= A0).
Local Notation bor g := (is_borel_function (g : Y -> line)).
Local Notation off g := (forall x, ~ outer x -> g x = 0).
Local Notation Ju z := (u (pos z)*Jp z).

(** Source for [aer_weighted_reciprocal]: blueprint lt:new-chart-volume
    and lt:config. A Borel extension suffices in the area identity. *)
Lemma aer_weighted_reciprocal :
  exists r : T -> R, [ /\ bor r, off r,
    (forall x, `|r x| <= c*A0) & forall x, outer x -> r x = (a x)^-1 ].
Proof.
have [_ _ _ cont] := aer_scaled_reference chart cq qa cm dc dm cp oq.
have [r [br ro rb eq]] := aer_scalar_reciprocal ap density cont.
exists (fun x => c*r x); split.
- have bc : is_borel_function (fun _ : Y => (c : line)).
    apply: continuous_borel_function=> x.
    exact (@cvg_cst [the topologicalType of line] c Y (nbhs x) _).
  exact (borel_finite_real_product bc br).
- by move=> x out; rewrite (ro x out) mulr0.
- by move=> x; rewrite normrM (gtr0_norm cp); exact (ler_wpM2l (ltW cp) (rb x)).
by move=> x ux; rewrite (eq x ux) invfM mulrA (mulfV (lt0r_neq0 cp)) mul1r.
Qed.

(** Source for [aer_weighted_division]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The same test occurs in the
    base divergence and in the distributional derivative. *)
Lemma aer_weighted_division (g : T -> R) (H0 : R) :
  bor g -> 0 <= H0 -> (forall x, `|g x| <= H0) -> off g ->
  exists b : R, int V (fun z => lift (fun x => g x / a x) (F z) * Ju z) b /\
    int vol (fun x => g x * f x) b.
Proof.
move=> bg hn bd go.
have [r [br ro rb eq]] := aer_weighted_reciprocal.
pose h x := g x * r x.
have bh : bor h := borel_finite_real_product bg br.
have hb x : `|h x| <= H0*(c*A0).
  by rewrite /h normrM; exact (ler_pM (normr_ge0 _) (normr_ge0 _) (bd x) (rb x)).
have ho : off h by move=> x out; rewrite /h (go x out) mul0r.
have [b [vi bi]] := aer_weighted_chart_test tube mn integral proper smooth chart cm
  dc dm cq qa oq bu unit bh (mulr_ge0 hn (ltW (mulr_gt0 cp ap))) hb ho.
have equal : h = (fun x => g x / a x).
  apply: funext=> x; rewrite /h; case: (pselect (outer x))=> ux.
  - by rewrite (eq x ux).
  by rewrite (go _ ux) !mul0r.
have same : (fun x => h x * a x * f x) = (fun x => g x * f x).
  apply: funext=> x; rewrite equal; case: (pselect (outer x))=> ux.
  - rewrite divfK //; apply: lt0r_neq0.
    exact (aer_chart_volume_positive chart dc dm (@qa x (@oq x ux))).
  by rewrite (go _ ux) !mul0r.
exists b; by rewrite equal in vi; rewrite same in bi.
Qed.
(** Source for [aer_weighted_summable]: blueprint lt:config.
    Test with the reciprocal Jacobian on the full outer ball
    and use the extension by zero. *)
Lemma aer_weighted_summable : summable_real_functions vol f.
Proof.
have [r [br ro rb eq]] := aer_weighted_reciprocal.
have [b [_ bi]] := aer_weighted_chart_test tube mn integral proper smooth chart cm
  dc dm cq qa oq bu unit br (ltW (mulr_gt0 cp ap)) rb ro.
have same : (fun x => r x * a x * f x) = f.
  apply: funext=> x; case: (pselect (outer x))=> ux.
  - have pos := aer_chart_volume_positive chart dc dm (@qa x (@oq x ux)).
    by rewrite (eq x ux) (mulVf (lt0r_neq0 pos)) mul1r.
  by rewrite (aer_chart_count_off psi _ ux) mulr0.
by exists b; rewrite -same.
Qed.
End WeightedDivision.
