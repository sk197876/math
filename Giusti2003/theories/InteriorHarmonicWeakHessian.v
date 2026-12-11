(** Giusti (2003), section 10.2, equations (10.30)–(10.31).
    Identify the gradients of the harmonic directional derivatives
    with the actual weak Hessian. The directional derivative index is
    the inner differentiation index of the weak Hessian. *)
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
From Federer Require Import EllipticDirectionalDerivative EllipticHarmonicDirectional.
From Giusti2003 Require Import BoundaryWeakDerivativeAgreement.
From Giusti2003 Require Import InteriorHomogeneousRepresentative.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section InteriorHarmonicWeakHessian.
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

Variables (A : S_m H R^o 2) (f : X -> Y) (F : X -> H) (G : 'I_m -> X -> H).
Local Notation vi i := (@elliptic_directional_derivative R m k U (e i) f).
Local Notation hess i l j x := (G l x (e i) j).
Local Notation Hcol i x := (@giusti_10_61_assemble_gradient R m k (fun l j => hess i l j x)).

Theorem giusti_10_30_interior_harmonic_weak_hessian :
  is_constant_elliptic_harmonic U A f -> AE [set x : T | F x=Dm f x] ->
  (forall i l j, has_weak_derivative hU (gt_one_coordinate_multiindex l)
    (fun x => F x (e i) j) (fun x => hess i l j x)) ->
  (forall i, is_constant_elliptic_harmonic U A (vi i)) /\
  AE [set x : T | forall i l j, Dm (vi i) x (e l) j=hess i l j x].
Proof.
move=> hHarm hAgree hD2.
have hv i := @elliptic_harmonic_directional R m k U A (e i) f hHarm.
split; first exact hv.
have hUM := @elliptic_open_ball_measurable R m b rho.
have hIn := @measure_restrict_almost_everywhere_set R T mu hm U.
have hF := @measure_almost_everywhere_and R T lam hlam _ _ hIn hAgree.
have hEntry i l j : AE [set x : T | Dm (vi i) x (e l) j=hess i l j x].
  have hw : forall ll jj, has_weak_derivative hU (gt_one_coordinate_multiindex ll)
    (fun x => vi i x jj) (fun x => Hcol i x (e ll) jj).
    move=> ll jj.
    have e0 : (fun x => Hcol i x (e ll) jj) = (fun x => hess i ll jj x).
      by apply: funext=> x; rewrite giusti_10_61_assembled_gradientE.
    rewrite e0.
    have hF0 : AE [set x : T | F x (e i) jj=vi i x jj].
      apply: (@measure_almost_everywhere_mono R T lam hlam _ _ _ hF)=> x [hx hEqx].
      change (F x (e i) jj=vi i x jj).
      change (F x=Dm f x) in hEqx.
      by rewrite (@elliptic_directional_derivativeE R m k U (e i) f x hx) hEqx.
    apply: (@giusti_10_3_weak_derivative_almost_agreement R m U hU hUM 1%N (gt_one_coordinate_multiindex ll)
      _ _ _ _ (hD2 i ll jj) hF0).
    apply: (@measure_almost_everywhere_mono R T lam hlam _ _ _
      (@measure_almost_everywhere_true R T lam hlam))=> x _.
    reflexivity.
  have hC jj := @elliptic_class_one_coordinate R m k b rho (vi i) ((hv i).1 1%N) jj.
  have hEx jj := @elliptic_continuous_density_distribution R m U hU (fun x => vi i x jj)
    (@norm_class_lower R X R^o NX NS GX GS U _ 1%N 0%N (leq0n _) (hC jj)).
  have [Dist hDist] := choice hEx.
  have hWD := @giusti_10_28_weak_coordinate_distribution R m k b rho (vi i)
    (fun x => Hcol i x) Dist l j (hDist j) (hw l j).
  have hCD := @elliptic_density_directional_action R m U hU (fun x => vi i x j)
    (Dist j) (e l) (hC j) (hDist j).
  have hEq0 := @giusti_10_28_distributional_density_agreement R m b rho (Der l (Dist j)) _ _ hWD hCD.
  have hB := measure_almost_everywhere_and hlam hIn hEq0.
  apply: (@measure_almost_everywhere_mono R T lam hlam _ _ _ hB)=> x [hx hEqx].
  change (Dm (vi i) x (e l) j=hess i l j x).
  rewrite -(@elliptic_class_one_coordinate_gradient R m k b rho (vi i) ((hv i).1 1%N) x l j hx).
  change (Hcol i x (e l) j=elliptic_scalar_gradient U (fun y => vi i y j) x (e l)) in hEqx.
  by rewrite giusti_10_61_assembled_gradientE in hEqx; rewrite -hEqx.
pose J := [the choiceType of ('I_m * ('I_m * 'I_k))%type].
have hA := @measure_almost_everywhere_countable R T J lam hlam setT
  (fun (ij : J) => [set x : T | Dm (vi ij.1) x (e ij.2.1) ij.2.2=hess ij.1 ij.2.1 ij.2.2 x])
  (countableP _) (fun ij _ => hEntry ij.1 ij.2.1 ij.2.2).
apply: (@measure_almost_everywhere_mono R T lam hlam _ _ _ hA)=> x hx i l j.
exact: hx (i,(l,j)) Logic.I.
Qed.
End InteriorHarmonicWeakHessian.
