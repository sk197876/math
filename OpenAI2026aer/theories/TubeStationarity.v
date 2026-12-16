(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The support of the weighted field over a compact subset of
    the reference surface. *)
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
From OpenAI2026aer Require Import RadialField.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TubeStationarity.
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
Variable m : nat.
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variable V : set L -> \bar R.
Local Notation var0 := (@allard_local_total_first_variation R n m U V U = 0%E).
Local Notation int a b := (is_measure_integral V (real_total_integrand a) b%:E).
Hypotheses (ou : open U) (var : allard_local_varifold V) (stationary : var0).
Variables (P : X -> X) (S K : set X).
Hypotheses (proper : @aer_proper_on_support R n m U V P S)
  (cp : norm_class GN GN U P 1%N) (ck : compact K) (ks : K `<=` S).

(** Source for [aer_weighted_tube_stationarity]: blueprint
    lt:new-class-one and in:frequency. The product needs compact
    support only on the relative support of the weight measure. *)
Theorem aer_weighted_tube_stationarity (w : E -> R) (Dw : E -> H)
    (g : E -> E) (Dg : E -> Hom E E) :
  is_norm_class_one_field N abs U w Dw ->
  is_norm_class_one_field N N U g Dg ->
  (forall x, U x -> ~ K (P x) -> w x *: g x = 0) ->
  int (fun z => w (pos z)*IP (Dg (pos z)) (T z) +
    Dw (pos z) (T z (g (pos z)))) 0.
Proof.
move=> sw sg off.
have cw := (@norm_class_firstP R E R^o N abs GN GA U w).2 (ex_intro _ Dw sw).
have cg := (@norm_class_firstP R E E N N GN GN U g).2 (ex_intro _ Dg sg).
have ch := norm_class_scalar_product cw cg.
have [F df] := (@norm_class_firstP R E E N N GN GN U _).1 ch.
have raw := aer_stationarity_over_compact ou var stationary proper cp ck ks df off.
move: raw; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> z.
have uz : U (pos z) := set_valP z.
have d := norm_differential_scalar_product GN GN
    (norm_class_one_differential sw uz) (norm_class_one_differential sg uz).
have rule := norm_differential_unique GN GN (norm_class_one_differential df uz) d.
rewrite /simplified_first_variation_integrand rule.
exact (@allard_first_variation_scalar_product_integrand R n m w g Dw Dg (inc z)).
Qed.
Variables (t rho : X -> R) (v : X -> E) (p : nat) (r : R).
Hypotheses (p3 : (3 <= p)%N) (r0 : 0 < r)
  (radial : @aer_squared_radius R n U t rho v)
  (outside : forall x, U x -> ~ K (P x) -> r^+2 <= t x).

(** Source for [aer_radial_stationarity]: blueprint in:frequency,
    eq:in:normalflux and eq:in:horizontalidentity. Multiply the
    first variation by the square of the radius and by the
    common normalising factor a. *)
Theorem aer_radial_stationarity (g : E -> E) (Dg : E -> Hom E E) (a : R) :
  is_norm_class_one_field N N U g Dg ->
  int (fun z =>
    r^+2 * (a*aer_phi p r (t (pos z)) * IP (Dg (pos z)) (T z)) -
    a*aer_psi p r (t (pos z)) * rho (pos z) * B (g (pos z)) (T z (v (pos z)))) 0.
Proof.
move=> sg.
have [L [sl dl]] := aer_phi_field r p3 radial.
have off x (ux : U x) (out : ~ K (P x)) : aer_phi p r (t x) *: g x = 0.
  have p0 := leq_trans (erefl true : (1 <= 3)%N) p3.
  by rewrite (aer_phi_outside p0 r0 (outside ux out)) scale0r.
have raw := aer_weighted_tube_stationarity sl sg off.
have test := real_total_integral_scale var.1 (a*r^+2) raw.
rewrite mulr0 in test.
move: test; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> z.
have uz : U (pos z) := set_valP z.
have proj := projection_grassmannP (inc z).2.
rewrite (dl _ _ uz) (inner_symmetric hB (v _)) (orthogonal_projector_symmetric proj).
rewrite mulrDr [a*r^+2]mulrC [r^+2*a * (-_ / _)]mulrAC.
by rewrite [r^+2 * (_ / _)]mulrC divfK ?gt_eqF ?exprn_gt0 //; ring.
Qed.
End TubeStationarity.
