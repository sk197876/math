(** Giusti (2003), section 10.2, equations (10.28)–(10.31).
    In the interior, apply Federer 5.2.6 to the homogeneous
    comparison. The smooth representative and its classical
    gradient agree with the original weak data almost everywhere,
    by the test-density uniqueness in Gilbarg–Trudinger §7.3. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  FieldCoordinateFunctional FieldCoordinateExpansion EuclideanInnerProduct
  EuclideanRankOneInner EuclideanHomInnerCharts HomInnerCoordinates
  EuclideanCoordinateMetric EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormClassOneUP
  NormRegularity NormRegularityLinearMaps NormRegularityOperations
  NormRegularityBilinear NormRegularityFiniteSum CoveringFamilyUP
  MetricClosedBalls SymmetricForms CurrentMapDifferential SmoothCompactSet
  SmoothFunctionSupport SmoothTestSpaces SmoothTestEvaluation Distributions
  MeasureUP
  MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral
  RealSubsetIntegralGraph RealSubsetIntegralAgreement SummableRealFunctionUP
  SummableRealArithmetic EllipticSystemForms ConstantEllipticHarmonic
  EllipticCoordinateEnergy EllipticFiniteTestIntegrals EllipticScalarGradient
  EllipticScalarTestValues EllipticDistributionSystem
  EllipticDistributionLimitUP EllipticScalarDensityLimit
  EllipticScalarDistributionUnique EllipticDensityDifferentialAction
  EllipticGradientTestBound EllipticInwardBalls EllipticDistributionRegularity
  EllipticContinuousDensityDistribution EuclideanBallVolume
  InnerNormedTopology BorelRegularMeasureUP CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasureFiniteCharacteristicIntegral
  LatticeL1ApproximationLaws EuclideanStiefelInnerSplitting.
From Federer Require Import HomCompositionDeterminant ClassOneWeakHarmonic DistributionDirectionalDerivative SymmetricMonomialTuples
  DistributionIteratedDerivative RestrictedIntegralIdentity MeasureRestriction.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevFirstOrderTest SobolevCompactTestLp.
From Federer Require Import MeasurableFunctionUP PartialFunctionBasic
  MeasureIntegralGraphEquivalence RadialHolderExtensionPolar TotalScalarLpFiniteSeminorm InnerProductUP.
From Giusti2003 Require Import DirichletGradientAssembly DirichletEuclideanMeasurability
  BoundaryVolumeLoad BoundaryRestrictedSquareMajorant BoundaryTangentialGradientMoment.
From Federer Require Import MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction EuclideanCoordinateTopology
  EllipticL2 TotalScalarLpUP.
From GT2001 Require Import WeakDensityLocal.
From Giusti2003 Require Import InteriorIntegrableDensity InteriorWeakDistributionalEquation.
From mathcomp Require Import cardinality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section InteriorHomogeneousRepresentative.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation B i j := (euclidean_rank_one_hom (e i) (v j)).
Variables (b : T) (rho : R).
Local Notation U := (metric_open_ball b rho).
Local Notation hU := (@elliptic_euclidean_ball_interior R m b rho).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD :=
  (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation dv := (@distribution_value R X R^o NX NS GX GS U hU).
Local Notation DP i := (@distribution_test_directional_derivative R X R^o
  NX NS GX GS U hU E ev hE D hD (e i)).
Local Notation Der i := (@distribution_directional_derivative R X R^o
  NX NS GX GS U hU E ev hE D hD (e i)).
Local Notation Dm := (@current_map_differential R m k U).
Local Notation lam := (measure_restrict mu U).
Local Notation hlam := (measure_restrict_is_measure hm U).
Local Notation HT := (inner_metric_space hH).
Local Notation Ms f := (is_measure_measurable_function lam (partial_function_total (f : T -> HT))).
Local Notation I g a := (is_measure_integral lam (real_total_integrand g) a%:E).
Local Notation dens Dist f := (@is_elliptic_scalar_distribution_density R m U hU Dist f).
Local Notation AE P := (measure_almost_everywhere lam P).

Lemma giusti_10_28_distributional_density_agreement (Dist : DD) (v w : X -> R^o) :
  dens Dist v -> dens Dist w -> AE [set x : T | v x = w x].
Proof.
move=> hv hw.
have hTests theta : is_measure_subset_integral mu U
    (real_total_integrand (fun x : T => (v x-w x)*tv theta x)) 0%E.
  have hM := @elliptic_open_ball_measurable R m b rho.
  have h1 := (@restricted_integral_zero_extension_iff R T mu hm U _ _ hM).2 (hv theta).
  have h2 := (@restricted_integral_zero_extension_iff R T mu hm U _ _ hM).2 (hw theta).
  have hS := @real_total_integral_subtract R T lam hlam _ _ _ _ h1 h2.
  rewrite subrr in hS.
  apply: (@restricted_integral_zero_extension_iff R T mu hm U _ _ hM).1.
  by apply: (measure_integral_graph_equivalent _ hS)=> x z; rewrite !real_total_integrand_graph mulrBl.
have h := @gt_7_3_zero_test_density R m U hU (fun x => v x-w x) hTests.
have h0 : AE [set x : T | v x-w x=0].
  rewrite /measure_almost_everywhere /measure_restrict -setDE.
  exact h.
apply: (@measure_almost_everywhere_mono R T lam hlam _ _ _ h0)=> x.
by change (v x-w x=0 -> v x=w x); move/eqP; rewrite subr_eq0=> /eqP.
Qed.

Variables (A : S_m H R^o 2) (u : X -> Y) (F : X -> H).
Theorem giusti_10_28_interior_homogeneous_representative a :
  0 < rho -> is_strongly_elliptic_form A ->
  (forall j, total_scalar_lp lam 1%E (fun x => u x j)) ->
  (forall i j, has_weak_derivative hU (gt_one_coordinate_multiindex i)
    (fun x => u x j) (fun x => F x (e i) j)) ->
  Ms F -> I (fun x => (NH (F x))^+2) a ->
  (forall th, is_elliptic_system_test U th ->
    is_measure_subset_integral mu U
      (real_total_integrand (fun x => elliptic_form_value A (F x) (Dm th x))) 0%E) ->
  exists w : X -> Y, is_constant_elliptic_harmonic U A w /\
    (elliptic_ball_l2_norm b rho (partial_function_total (fun x : T => (Dm w x : HT))) <=
      (Num.sqrt a)%:E)%E /\
    AE [set x : T | u x=w x /\ F x=Dm w x].
Proof.
move=> hR hStrong hL hGrad hF hA hEq.
have hUM := @elliptic_open_ball_measurable R m b rho.
have hEx j := @giusti_10_28_summable_coordinate_distribution R m U hU hUM _ (hL j).
have [Dist hDist] := choice hEx.
have hSys := @giusti_10_28_interior_distributional_equation R m k b rho A u F Dist hDist hGrad hEq.
have hGradB := @giusti_10_28_interior_distributional_gradient_bound R m k b rho u F Dist a hDist hGrad hF hA.
have [w [hW [hWnorm hRep]]] := @federer_5_2_6_strongly_elliptic R m k b rho A (Num.sqrt a)
  Dist hR hStrong hSys hGradB.
exists w; split; first exact hW.
split; first exact hWnorm.
have hUj j := @giusti_10_28_distributional_density_agreement (Dist j)
  (fun x => u x j) (fun x => w x j) (hDist j) (hRep j).
have hUa := @measure_almost_everywhere_countable R T [the choiceType of 'I_k] lam hlam
  setT _ (countableP _) (fun j _ => hUj j).
have hU0 : AE [set x : T | u x=w x].
  apply: (@measure_almost_everywhere_mono R T lam hlam _ _ _ hUa)=> x hx.
  by apply/ffunP=> j; exact: hx j Logic.I.
have hFi i j : AE [set x : T | F x (e i) j = Dm w x (e i) j].
  have hWD := @giusti_10_28_weak_coordinate_distribution R m k b rho u F Dist i j
    (hDist j) (hGrad i j).
  have hCD := @elliptic_density_directional_action R m U hU (fun x => w x j) (Dist j) (e i)
    (@elliptic_class_one_coordinate R m k b rho w (hW.1 1%N) j) (hRep j).
  have hEq0 := @giusti_10_28_distributional_density_agreement (Der i (Dist j)) _ _ hWD hCD.
  have hB := measure_almost_everywhere_and hlam
    (@measure_restrict_almost_everywhere_set R T mu hm U) hEq0.
  apply: (@measure_almost_everywhere_mono R T lam hlam _ _ _ hB)=> x [hx hEqx].
  change (F x (e i) j = Dm w x (e i) j).
  rewrite -(@elliptic_class_one_coordinate_gradient R m k b rho w (hW.1 1%N) x i j hx).
  exact hEqx.
pose J := [the choiceType of ('I_m * 'I_k)%type].
have hFa := @measure_almost_everywhere_countable R T J lam hlam
  setT (fun (ij : J) => [set x : T | F x (e ij.1) ij.2 = Dm w x (e ij.1) ij.2])
  (countableP _) (fun ij _ => hFi ij.1 ij.2).
have hF0 : AE [set x : T | F x=Dm w x].
  apply: (@measure_almost_everywhere_mono R T lam hlam _ _ _ hFa)=> x hx.
  have ec i : F x (e i) = Dm w x (e i).
    by apply/ffunP=> j; exact: hx (i,j) Logic.I.
  apply: hom_ext=> y.
  have eSum (L : H) : L y = \sum_i y i*:L (e i).
    rewrite -{1}(euclidean_coordinate_expansion y) linear_sum.
    by apply: eq_bigr=> i _; rewrite linearZ.
  by rewrite !eSum; apply: eq_bigr=> i _; rewrite ec.
exact: (@measure_almost_everywhere_and R T lam hlam _ _ hU0 hF0).
Qed.
End InteriorHomogeneousRepresentative.
