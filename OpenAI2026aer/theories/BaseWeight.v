(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The reference term for the horizontal radial test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates TangentConeUP NormCoordinateSystemUP NormMetric
  NormBoundedLinearTopology MeasureUP MeasureSubsetIntegral SummableRealFunctionUP
  HausdorffMeasure NormClassZeroTopology EuclideanSubmanifoldUP
  RealSubsetIntegralGraph MeasureIntegralUP.
From Allard Require Import AllardFiniteTangentProjector.
From MK2 Require Import HeightCurvatureSecondForm.
From OpenAI2026aer Require Import TangentTensor ChartLocal.
From mathcomp Require Import finmap.
From Federer Require Import CompactFiniteCover SubmanifoldCoordinateSystems
  SummableRealArithmetic NormDifferentialScalarProduct NormRegularityBilinear.
From Allard Require Import AllardRadialSmoothLocalisation.
From Federer Require Import NormDifferentialSubtraction LatticeL1ApproximationLaws
  InnerNormTopologyAdapters.
From Federer Require Import SmoothZeroExtension NormDifferentialLocal ContinuousMultilinearSealed.
From OpenAI2026aer Require Import BaseDivergence.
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
From OpenAI2026aer Require Import RadialKernel RadialWeights.
From OpenAI2026aer Require Import PositivePower.
From Federer Require Import ProductInnerDifferential RadonSupport MeasureIntegralUniqueness.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds AllardOrthogonalProjectors
  AllardFirstVariation AllardFirstVariationScalarProduct.
From OpenAI2026aer Require Import BaseDistance ShapeTrace.
From OpenAI2026aer Require Import BaseLocal ScalarWeight.

From mathcomp Require Import ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BaseWeight.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Variable S : set Y.
Hypothesis surface : @is_euclidean_submanifold R n m 2 S.
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Ha := (@hausdorff_measure R Y m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Variables U W K : set Y.
Hypotheses (ow : open W) (ck : compact K) (kw : K `<=` W) (ks : K `<=` S).
Variables (s rho : Y -> R) (u Z : Y -> V) (DZ : V -> Hom V V).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (field : is_norm_class_one_field NV NV setT Z DZ)
  (tang : forall y, S y -> norm_tangent_cone NV S y (Z y))
  (zrad : forall y, S y -> W y -> Z y = rho y *: u y).
Variables (p : nat) (r : R).
Hypotheses (p3 : (3 <= p)%N) (r0 : 0 < r)
  (outside : forall y, S y -> ~ K y -> r^+2 <= s y).
Local Notation f y := (aer_phi p r (s y)).
Local Notation g y := (aer_psi p r (s y)).
Local Notation div y := (IP (DZ y) (tau y)).
Local Notation weighted := (fun y : V => f y *: Z y).

(** Source for [aer_radius_direction]: blueprint in:frequency,
    preceding eq:in:horizontalidentity. *)
Lemma aer_radius_direction y (Ds : V -> Hom V R^o) :
  (forall y w, S y -> W y -> norm_tangent_cone NV S y w ->
    Ds y w = 2*rho y*B (u y) w) -> S y -> W y ->
  Ds y (tau y (Z y)) = 2*(rho y)^+2.
Proof.
move=> ds sy wy.
have fixed := height_projector_fixed surface sy (tang sy).
rewrite fixed (ds y _ sy wy (tang sy)) (zrad sy wy) (inner_scaler hB) -(inner_norm_sqr hB).
case: (aer_distance_unit dist sy wy)=> [[-> _]|[_ ->]]; ring.
Qed.

(** Source for [aer_base_weight_field]: blueprint in:frequency,
    preceding eq:in:horizontalidentity. *)
Lemma aer_base_weight_field :
  exists F : V -> Hom V V, is_norm_class_one_field NV NV W weighted F /\
    forall y, S y -> W y -> IP (F y) (tau y) =
      f y * div y - g y * (rho y)^+2 / r^+2.
Proof.
have [Ds [ss ds]] := aer_distance_differential dist.
have cs := (@norm_class_firstP R V R^o NV abs GV GA W s).2 (ex_intro _ _ ss).
have sf := aer_phi_scalar_field r p3.
have cf := (@norm_class_firstP R R^o R^o abs abs GA GA setT _).2 (ex_intro _ _ sf).
have cw := @norm_class_compose_on R V R^o R^o NV abs abs GV GA GA W setT
  s (aer_phi p r) 1%N (fun _ _ => I) cs cf.
have cz := norm_class_open_restriction (fun y (_ : W y) => I)
  (fun y wy => (norm_class_continuous cs wy).1)
  ((@norm_class_firstP R V V NV NV GV GV setT Z).2 (ex_intro _ _ field)).
have [F df] := (@norm_class_firstP R V V NV NV GV GV W weighted).1
  (norm_class_scalar_product cw cz).
exists F; split=> // y sy wy.
pose Dw x := hom_comp (coef (-((r^+2)^-1) * (p%:R*aer_phi p.-1 r (s x)))) (Ds x).
have dw := @norm_differential_compose_on R V R^o R^o NV abs abs GV GA GA W setT
  s (aer_phi p r) y (Ds y) _ (fun _ _ => I) (norm_class_one_differential ss wy)
  (norm_class_one_differential sf I).
have dz := norm_differential_restrict (fun y (_ : W y) => I)
  (norm_class_continuous cs wy).1 (norm_class_one_differential field I).
have rule := norm_differential_unique GV GV (norm_class_one_differential df wy)
  (norm_differential_scalar_product GV GV dw dz).
have prod := @allard_first_variation_scalar_product_integrand R n m
  (fun y => f y) Z Dw DZ (y,aer_tangent_plane surface sy).
rewrite rule.
apply: (eq_trans prod).
change (f y * div y + Dw y (tau y (Z y)) = f y * div y - g y * (rho y)^+2 / r^+2).
rewrite /Dw hom_compE (aer_radius_direction ds sy wy).
change (f y * div y + 2*(rho y)^+2 * (-((r^+2)^-1) * (p%:R*aer_phi p.-1 r (s y))) =
  f y * div y - g y * (rho y)^+2 / r^+2).
by rewrite /aer_psi; ring.
Qed.
(** Source for [aer_base_weight_integral]: blueprint in:frequency,
    the reference identity preceding eq:in:horizontalidentity. *)
Theorem aer_base_weight_integral (a : R) :
  is_measure_subset_integral Ha S (real_total_integrand
    (fun y => a*g y*(rho y)^+2 - r^+2*(a*f y*div y))) 0%E.
Proof.
have [F [df formula]] := aer_base_weight_field.
pose j (y : Y) := if `[<S y>] then f y*div y-g y*(rho y)^+2/r^+2 else 0.
have p2 := leq_trans (erefl true : (2 <= 3)%N) p3.
have p0 := leq_trans (erefl true : (1 <= 3)%N) p3.
have tangent y (sy : S y) (_ : W y) : norm_tangent_cone NV S y (weighted y).
  have fixed := height_projector_fixed surface sy (tang sy).
  have tr := @aer_tangent_range R n m S surface y (weighted y) sy.
  by rewrite (linZ (hom_linear _)) fixed in tr.
have off y (sy : S y) (_ : W y) (ny : ~ K y) : weighted y = 0.
  by rewrite (aer_phi_outside p0 r0 (outside sy ny)) scale0r.
have on y (ky : K y) : j y = IP (F y) (tau y).
  by rewrite /j (asboolT (@ks _ ky)) (formula y (@ks _ ky) (@kw _ ky)).
have zero y (ny : ~ K y) : j y = 0.
  rewrite /j; case: asboolP=> // sy.
  have high := outside sy ny.
  by rewrite (aer_phi_outside p0 r0 high) (aer_psi_outside p2 r0 high) !mul0r subrr.
have raw := aer_local_divergence surface ow ck kw ks df tangent off on zero.
have scaled := real_total_integral_scale (@hausdorff_measure_is_measure R Y m)
  (-(a*r^+2)) raw.
rewrite mulr0 in scaled.
apply: (@real_subset_integral_total R Y Ha S _ _ 0%E _ _).2 scaled.
- move=> y sy; rewrite /j (asboolT sy); field; by rewrite gt_eqF ?exprn_gt0.
by move=> y ny; rewrite /j; case: asboolP=> //; rewrite mulr0.
Qed.
End BaseWeight.
