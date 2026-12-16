(** OpenAI (2026), Lemma 2.7. Mass outside the
    neighbourhood of a selected configuration in a chart. *)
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
  MultiplierScale MultiplierGradient.

From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable
  MeasureCharacteristicIntegral MeasureAlmostBasic BorelFamilyBasic.
From OpenAI2026aer Require Import ScalarEnergy.

From Federer Require Import CharacteristicBorel RadonBorelRegularity
  SummableRealArithmetic LatticeL1ApproximationLaws HausdorffClosedCoverAgreement.

From Federer Require Import MeasureSplit MeasureFiniteUnionBound.
From OpenAI2026aer Require Import NormalList ListMatching ConfigurationFibre MissingArea.

From OpenAI2026aer Require Import PhysicalOrder ScalarSelection ScalarMass ConfigurationOutside.
From Federer Require Import EuclideanBallVolume MeasureScaleIntegral MeasureScaleBorelRegular.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationMass.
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
Local Notation Jp z := (@image_bundle_jacobian R n m P (inc z)).
Local Notation points := (@aer_counted_points R n m U V P).
Local Notation e := (aer_tube_tilt tube).
Local Notation l := (@aer_tube_weight R n m S U Xi D curved).
Local Notation M := ((2:R)^+m).
Local Notation coef := (M*(1+M*k^+2)).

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
Variables (j q : nat) (g : X -> R_n R j) (u : 'I_q -> R_n R j).
Variable qp : (0 < q)%N.
Local Notation dist x := (aer_list_distance qp u (g x)).
Local Notation ball := [set x : Y | NT x < 1].
Local Notation patch := (psi @` ball).
Local Notation cl := (@metric_closed_ball R Y 0 1).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation omega := (euclidean_unit_ball_volume R m).
Variables (s A0 delta0 d B1 J0 w : R).
Local Notation c := ((s^+m)^-1).
Local Notation scaled := (measure_scale c mu).
Local Notation prj := (measure_scale c rho).
Local Notation err := (J0+A0*((8+4*q%:R)*B1)).
Hypotheses (sp : 0 < s) (ap : 0 < A0)
  (density : forall x, outer x -> A0^-1 <= c*a x <= A0)
  (dn : 0 <= d) (mass : (c%:E * (proj e Z + proj l Z) <= d%:E)%E).
Variables (mp : is_measure prj) (rp : is_radon_measure prj)
  (mr : is_measure scaled) (rr : is_radon_measure scaled).
Hypothesis sel : aer_ball_selection (fun x => c*a x) mp rp mr rr (fun x => count (psi x))
  A0 delta0 d B1 J0 w q.

(** Source for [aer_configuration_compact]: blueprint lt:config,
    all support points. The image of the closed unit ball
    stays in the outer chart. *)
Lemma aer_configuration_compact :
  [ /\ compact (psi @` cl : set X), psi @` cl `<=` S,
    patch `<=` psi @` cl & psi @` cl `<=` Z ].
Proof.
have eqn x : cl x = (NT x <= 1) by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
have co : cl `<=` outer.
  by move=> x; rewrite eqn=> x1; apply: (le_lt_trans x1); rewrite ltr1n.
have ca : cl `<=` A by move=> x cx; exact (@qa _ (@oq _ (co _ cx))).
split.
- exact (aer_chart_compact_image chart (@euclidean_closed_metric_ball_compact R m 0 1) ca).
- exact (aer_projected_patch chart ca).
- by move=> y [x ux <-]; exists x=> //; rewrite eqn; exact (ltW ux).
by move=> y [x cx <-]; exists x=> //; exact (co _ cx).
Qed.

(** Source for [aer_configuration_mass]: blueprint lt:config,
    all support points. The first term is the contribution of
    the bad fibres. The remaining two coefficients come from
    the scalar variation and the projection Jacobian. *)
Theorem aer_configuration_mass (r delta : R) (O : set X) :
  0 <= delta -> aer_majority_configuration V p P g Ha patch u r delta ->
  borel_set O -> (forall x, O x -> U x -> patch (p x) /\ r < dist x) ->
  (weight O <= (s^+m*(q%:R*delta*(A0*omega)+(err+coef)*d))%:E)%E.
Proof.
move=> dn' majority bo far.
have [ck ks tk kz] := aer_configuration_compact.
have [b [_ bd eq]] := aer_scalar_radius_mass sp dn mass.
have [H0 [hp small hi]] := aer_configuration_outside high mn tensor dh flat
  integral proper smooth ck ks tk kz bd majority bo far.
have bad := aer_physical_mass chart cq qa cm dc dm oq sp qp sel ap density hp dn' small.
have value : s^+m*d = b by rewrite -eq mulrA (mulfV (lt0r_neq0 (exprn_gt0 m sp))) mul1r.
apply: (le_trans hi); apply: (le_trans (leeD bad (lexx _))).
rewrite -EFinD lee_fin -value.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End ConfigurationMass.
