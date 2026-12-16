(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The ambient derivative of the radial weight. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialArithmetic
  ContinuousMultilinearUP ContinuousMultilinearSealed ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth ScalarClassZeroMeasurable
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra RealMetricBackground NormMetric NormMetricScaleContinuity
  RealOpenIntervals NormDifferentialLocalMaximum ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import InwardCalculus.

From Federer Require Import TensorUP ProductInnerDifferential NormBilinearDifferentialAlgebra Hom InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws NormDifferentialBilinearProduct
  NormDifferentialSubtraction NormDifferentialFiniteCalculus
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialScalarProduct
  NormDifferentialLocal
  NormBoundedLinearTopology MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import MeanCutoff MeanPrimitive RadiusSquare.
From Federer Require Import InnerNormTopologyAdapters.

From Federer Require Import MetricSubsetBackground FiniteCoordinates HomInner
  HomInnerCoordinates SmoothCompactSet EuclideanClosedSupportTubeNorm NormRegularityBilinear
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic SummableIncreasingLimits LatticeL1ApproximationLaws.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardOrthogonalProjectors AllardFirstVariation AllardFirstVariationScalarProduct
  AllardLocalVarifolds AllardLocalFirstVariation AllardRadialTranslation
  AllardLocalVarifoldSimilarity AllardCompactnessStatement.
From MK2 Require Import HeightClassOneStationarity.
From OpenAI2026aer Require Import StationaryTests.
From OpenAI2026aer Require Import LocalStationarity ProjectionMass.
From OpenAI2026aer Require Import RadialKernel RadialWeights PositivePower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialField.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation D := (@has_real_curve_derivative R).
Variable n : nat.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation H := (Hom E R^o).
Variable U : set X.
Variables (t rho : X -> R) (v : X -> E).

(** Source for [aer_squared_radius]: blueprint in:new-variables.
    Using the square of the radius permits a differentiable test
    on the central fibre. *)
Definition aer_squared_radius :=
  (forall x, U x -> t x = (rho x)^+2) /\
  exists Dt : E -> H, is_norm_class_one_field N abs U t Dt /\
    forall x y, U x -> Dt x y = 2*rho x*B (v x) y.

(** Source for [aer_phi_field]: blueprint in:frequency, the
    computation of the ambient derivative preceding
    eq:in:horizontalidentity. *)
Theorem aer_phi_field (p : nat) (r : R) :
  (3 <= p)%N -> aer_squared_radius ->
  exists L : E -> H,
    is_norm_class_one_field N abs U (fun x => aer_phi p r (t x)) L /\
    forall x y, U x -> L x y =
      -(rho x * aer_psi p r (t x) * B (v x) y)/r^+2.
Proof.
move=> p3 [_ [Dt [st dt]]].
pose c := -((r^+2)^-1).
pose a : R^o -> R^o := fun y => c*y+1.
pose g : R^o -> R^o := fun y => (Num.max 0 y)^+p.
have [ca da] := allard_slice_smooth_affine c 1.
have ct := (@norm_class_firstP R E R^o N abs GN GA U t).2 (ex_intro _ Dt st).
have cu := @norm_class_compose_on R E R^o R^o N abs abs GN GA GA U setT
  t a 1%N (fun _ _ => I) ct (ca 1%N).
have sg := @aer_positive_power_field R p p3.
have cg := (@norm_class_firstP R R^o R^o abs abs GA GA setT g).2 (ex_intro _ _ sg).
have cw := @norm_class_compose_on R E R^o R^o N abs abs GN GA GA U setT
  (fun x => a (t x)) g 1%N (fun _ _ => I) cu cg.
have [L dl] := (@norm_class_firstP R E R^o N abs GN GA U _).1 cw.
have eqn x : a (t x) = 1-t x/r^+2 by rewrite /a /c mulNr mulrC addrC.
exists L; split.
- have same : (fun x => aer_phi p r (t x)) = (fun x => g (a (t x))).
    by apply: funext=> x; rewrite eqn.
  by rewrite same.
move=> x y ux.
have du := @norm_differential_compose_on R E R^o R^o N abs abs GN GA GA U setT
  t a x (Dt x) (coef c) (fun _ _ => I) (norm_class_one_differential st ux) (da _).
have dg := norm_class_one_differential sg (a := a (t x)) I.
have dw := @norm_differential_compose_on R E R^o R^o N abs abs GN GA GA U setT
  (fun x => a (t x)) g x _ _ (fun _ _ => I) du dg.
rewrite (norm_differential_unique GN GA (norm_class_one_differential dl ux) dw)
  !hom_compE dt // eqn.
change (2*rho x*B (v x) y*c * (p%:R * aer_phi p.-1 r (t x)) =
  -(rho x * aer_psi p r (t x) * B (v x) y)/r^+2).
by rewrite /aer_psi /c; ring.
Qed.
End RadialField.
