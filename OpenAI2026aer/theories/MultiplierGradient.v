(** OpenAI (2026), Lemma 2.7. The distributional derivative
    of the weighted count on a parameter ball. *)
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
  GradientRow GradientData CountAction CountPotential CountUniform PotentialWeakSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultiplierGradient.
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
Hypotheses (ow : open W) (stationary : @allard_local_total_first_variation R n m U V U = 0%E)
  (curv : @aer_tensor_derivative_bound R n S k Xi).
Variables (s L0 Lip b B1 : R).
Variable Du : E -> Hom E R^o.
Local Notation abs := (fun x : R^o => `|x|).
Local Notation e := (aer_tube_tilt tube).
Local Notation l := (@aer_tube_weight R n m S U Xi D curved).
Hypotheses (sp : 0 < s) (sl : s <= L0)
  (bounds : aer_scalar_chart_bounds A M0 c s L0)
  (ln : 0 <= Lip) (du : is_norm_class_one_field N abs U u Du)
  (der : aer_horizontal_multiplier tube Xi Z D curved Du Lip)
  (mass : (nu Z <= B1%:E)%E)
  (defect : (proj e Z + proj l Z <= b%:E)%E).
Local Notation M := ((2:R)^+m).
Local Notation cc := (@aer_scalar_curvature R m k).
Local Notation cost := (M*(1+M*k^+2)+3+cc).
Local Notation factor := (aer_scalar_column_factor A0 L0).
Local Notation big := ((m%:R+1)*(c*factor)+c*A0).
Local Notation len := (c*s*(A0*L0)).
Local Notation sm g := (summable_real_functions vol g).

(** Source for [aer_multiplier_partial]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The partial derivative of a
    compactly supported test is an admissible test for the
    weighted area formula. *)
Lemma aer_multiplier_partial g v r H0 (i : 'I_m) :
  r < 4 -> aer_bounded_test g v r H0 ->
  exists h : R, int V (fun z => lift (fun x => v i x / a x) (F z) * Ju z) h /\
    int vol (fun x => v i x * f x) h.
Proof.
move=> small test.
have ci := norm_class_continuous (aer_partial_smooth test i 0%N).
have pc : continuous (v i : Y -> line) by move=> x; exact (aer_scalar_continuous_at ci I).
have out : off (v i).
  move=> x nx; apply: (aer_partial_supported test i).
  by apply: (lt_le_trans small); rewrite leNgt; apply/negP.
exact (aer_weighted_division tube mn integral proper smooth chart cm dc dm cq qa oq
  bu unit cp ap density (continuous_borel_function pc) (aer_test_constant test)
  (aer_partial_bound test i) out).
Qed.

(** Source for [aer_multiplier_gradient]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The derivative of the volume
    factor cancels in the tangential divergence. It contributes
    to the norm bound for the horizontal differential. *)
Theorem aer_multiplier_gradient (sf : sm f) (fn : forall x, 0 <= f x) (t : R) :
  0 < t -> aer_gradient_inequality (aer_count_action sf fn)
    (cost*big*b + 2*len*Lip*(t^-1*b+t*B1)).
Proof.
move=> tp i g v r H0 small test.
have [r0 [_ _ rb ri]] := aer_weighted_reciprocal chart cm dc dm cq qa oq cp ap density.
have inv x (ux : outer x) : `|(a x)^-1| <= c*A0 by rewrite -(ri x ux).
pose K := @metric_closed_ball R Y 0 r.
have inside : K `<=` outer := aer_scalar_test_inside small.
have oa := subset_trans oq qa.
have ka := subset_trans inside oa.
have cb := aer_chart_compact_image chart (@euclidean_closed_metric_ball_compact R m 0 r) ka.
have ks : psi @` K `<=` S.
  by move=> _ [x kx <-]; exact (norm_coordinate_backward_membership chart (ka x kx)).1.
have kz : psi @` K `<=` Z by move=> _ [x kx <-]; exists x=> //; exact (inside x kx).
have data := aer_multiplier_bounds chart cm dc dm test i (aer_tube_manifold tube)
  ow oa small qa oq cp sp sl ap bounds density inv.
destruct data as [w [Dw [dw zero tang bd trc]]].
have hn := aer_test_constant test.
have l0 := le_trans (ltW sp) sl.
have cn := ltW cp.
have an := ltW ap.
have fac := (aer_scalar_column_factor_bound ap l0).2.2.
have bn := addr_ge0 (mulr_ge0 (addr_ge0 (ler0n R m) ler01) (mulr_ge0 cn fac))
  (mulr_ge0 cn an).
have vn := mulr_ge0 (mulr_ge0 cn (ltW sp)) (mulr_ge0 an l0).
have un x (_ : U x) : `|u x| <= 1 by rewrite (ger0_norm (andP (unit x)).1) (andP (unit x)).2.
have local : aer_horizontal_multiplier tube Xi (psi @` K) D curved Du Lip.
  by move=> z y ky; exact (@der z y (kz _ ky)).
have [h [vi bi]] := aer_multiplier_partial i small test.
have eq z := trc (F z) (@aer_tube_range R n m S U k tube (pos z) (set_valP z)).
have eq' z := congr1 (fun t : R => t * Ju z) (eq z).
rewrite -(funext eq') in vi.
have splitbd y (ky : (psi @` K) y) :=
  match bd y ky with And4 a b c d => (conj (conj a b) (conj c d)) end.
have cmp := aer_multiplier_variation tensor integral.1 stationary proper cb ks dw zero
  high dh tang mn curv flat smooth (mulr_ge0 bn hn) (fun y by' => (splitbd y by').1.2)
    (fun y by' => (splitbd y by').1.1) (fun y by' => (splitbd y by').2.2)
    (mulr_ge0 vn hn) ln (fun y by' => (splitbd y by').2.1) du un tp local kz mass defect vi.
have wi := aer_count_action_integral sf fn
  (norm_class_continuous (aer_partial_smooth test i 0%N)) (aer_partial_supported test i).
rewrite (EFin_inj (measure_integral_unique wi bi)).
apply: (le_trans cmp).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End MultiplierGradient.
