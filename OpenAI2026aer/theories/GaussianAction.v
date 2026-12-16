(** OpenAI (2026), Lemma 2.9. The derivative in scale of the
    signed mass on a compactly supported Gaussian test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology normedtype ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormDifferentialScalarProduct InnerMetric InnerNorm InnerCauchy
  InnerNormInequalities GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws TraceDefinition TraceCyclic HomInnerCoordinates
  HomInnerTrace OrthonormalFamilies FiniteCoordinates EuclideanHomOperator
  HomSpaceTopology HomNormBound RealMetricBackground.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors.
From OpenAI2026aer Require Import GaussianKernel GaussianDifferentiation GaussianField GaussianTrace.

From OpenAI2026aer Require Import GaussianCutoff GaussianProbes.
From Federer Require Import CompactSupportFunctionUP CompactSupportFunctionLattice
  LocalRealDerivativeAgreement RealCurveDerivativeUP RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic MeasureIntegralUniqueness RadonCompactScalarIntegral
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP BVCurveMeasurable
  RadonBorelRegularity BorelFunctionBasic RealIntegralFunctionalUP.
From OpenAI2026aer Require Import BundleCut RadiusSquare CompactPatchTest MassVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianAction.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation ON := (@euclidean_operator_norm R m m).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation line := (real_line_metric R).
Local Notation GA := (scalar_absolute_value_norm R).
Variable x : X.
Local Notation probe := (@compactly_supported_continuous_functions R X).
Variables (K : set X) (f : X -> R).
Hypotheses (ck : compact K) (cf : continuous (f : X -> line))
  (off : forall y, ~ K y -> f y = 0).
Local Notation D := (@has_real_curve_derivative R).
Local Notation G s := (aer_local_gaussian x s f).
Local Notation J s := (aer_local_rate x s f).
Variables (nu mu : set X -> \bar R).
Hypotheses (mn : is_measure nu) (rn : is_radon_measure nu)
  (mm : is_measure mu) (rm : is_radon_measure mu).
Local Notation F := (radon_compact_integral mn rn).
Local Notation Fi := (radon_compact_integral_laws mn rn).

(** Source for [aer_gaussian_radon_derivative]: blueprint lt:gaussian.
    The Radon functional represents the actual Gaussian integral
    at every positive radius. *)
Lemma aer_gaussian_radon_derivative (s : R) :
  0 < s -> D (fun r => F (G r)) s (F (J s)/s).
Proof.
move=> sp.
have kf : probe f := aer_patch_test ck cf off.
have sf : summable_real_functions nu f by exists (F f); exact (Fi kf).
have mt := borel_map_measure_measurable mn (radon_borel_regular mn rn)
  (continuous_borel_function (@aer_squared_distance_continuous R m x)).
have [I [L laws]] := @aer_gaussian_differentiation R X x m X nu mn
  (fun y => y) f mt sf.
have eqn r (rp : 0 < r) : I r = F (G r).
  have first := (laws r rp).1.
  have same : (fun y => aer_gaussian x r m y * f y) = G r.
    by apply: funext=> y; rewrite /aer_local_gaussian mulrC.
  rewrite same in first.
  exact (EFin_inj (measure_integral_unique first (Fi (aer_local_gaussian_test x r ck cf off)))).
have [_ [second diff]] := laws s sp.
have same : (fun y => aer_gaussian_rate x m s y * f y) = J s.
  by apply: funext=> y; rewrite /aer_local_rate mulrC.
rewrite same in second.
have rate := EFin_inj (measure_integral_unique second (Fi (aer_local_rate_test x s ck cf off))).
rewrite -rate.
apply: (@real_derivative_neighbourhood_agreement R I _ s s _ sp _ diff).
move=> r; rewrite ltr_norml=> /andP[lo _]; rewrite ltrBrDl addrN in lo.
exact (eqn r lo).
Qed.
End GaussianAction.
Section GaussianSignedAction.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation ON := (@euclidean_operator_norm R m m).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation line := (real_line_metric R).
Local Notation GA := (scalar_absolute_value_norm R).
Variable x : X.
Local Notation probe := (@compactly_supported_continuous_functions R X).
Variables (K : set X) (f : X -> R).
Hypotheses (ck : compact K) (cf : continuous (f : X -> line))
  (off : forall y, ~ K y -> f y = 0).
Local Notation D := (@has_real_curve_derivative R).
Local Notation G s := (aer_local_gaussian x s f).
Local Notation J s := (aer_local_rate x s f).
Variables (nu mu : set X -> \bar R).
Hypotheses (mn : is_measure nu) (rn : is_radon_measure nu)
  (mm : is_measure mu) (rm : is_radon_measure mu).
Variable q : R.
Local Notation M := (aer_mass_action mn rn mm rm q).

(** Source for [aer_gaussian_signed_derivative]: blueprint lt:gaussian.
    Subtract the differentiated reference mass. *)
Theorem aer_gaussian_signed_derivative (s : R) :
  0 < s -> D (fun r => M (G r)) s (M (J s)/s).
Proof.
move=> sp.
have d1 := @aer_gaussian_radon_derivative R m x K f ck cf off nu mn rn s sp.
have d2 := @aer_gaussian_radon_derivative R m x K f ck cf off mu mm rm s sp.
have diff := has_real_curve_derivative_subtract d1 (real_curve_derivative_scale q d2).
by rewrite /aer_mass_action mulrBl -mulrA.
Qed.

(** Source for [aer_gaussian_mass_derivative]: blueprint
    eq:lt:gaussian-curved. The constant c is the inverse m-th
    power of the physical chart scale. *)
Theorem aer_gaussian_mass_derivative (c s : R) :
  0 < s -> D (fun r => r^+2*(c*M (G r))) s
    (s^+2 * (2*(c*M (G s)) + c*M (J s))/s).
Proof.
move=> sp; apply: (aer_gaussian_square_derivative sp).
have diff := real_curve_derivative_scale c (aer_gaussian_signed_derivative sp).
by rewrite -mulrA.
Qed.
End GaussianSignedAction.
