(** OpenAI (2026), Lemma 2.1(3), blueprint lt:monotonicity.
    Differential of the squared distance to the centre. *)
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
From OpenAI2026aer Require Import MeanCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadiusSquare.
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
Variable p : X.
Local Notation j := (fun x : X => x-p).
Local Notation u := (fun x : X => N (j x)^+2).

(** Source for [aer_displacement_smooth]: blueprint lt:monotonicity,
    following eq:lt:mon:derivative. *)
Lemma aer_displacement_smooth :
  norm_class_all_orders GN GN setT j /\
  forall x, has_norm_differential N N setT j x Id.
Proof.
have inside x (_ : setT x) : norm_domain_interior N setT x by exists 1; split=> //; exact: ltr01.
have bound : norm_bounded_linear N N Id by exists 1; split; [exact: ler01|move=> v; rewrite mul1r].
split.
- move=> k; exact: (norm_class_subtract
    (@norm_class_linear R E E N N GN GN setT Id k inside bound)
    (@norm_class_constant R E E N N GN GN setT p k inside)).
move=> x; have d := norm_differential_subtract GN GN
  (@norm_differential_linear R E E N N GN GN setT x Id (inside x I) bound)
  (@norm_differential_constant R E E N N GN GN setT x p (inside x I)).
by rewrite subr0 in d.
Qed.

(** Source for [aer_radius_square_smooth]: blueprint lt:monotonicity,
    following eq:lt:mon:derivative. The same formula holds at p. *)
Lemma aer_radius_square_smooth :
  norm_class_all_orders GN GA setT u /\
  forall x, exists L : H, has_norm_differential N abs setT u x L /\
    forall v, L v = 2*B (j x) v.
Proof.
have [cj dj] := aer_displacement_smooth.
have bound (x y : E) : `|B x y| <= 1*(N x*N y) by rewrite mul1r; exact: inner_cauchy.
have eqn : u = (fun x => B (j x) (j x)) by apply: funext=> x; exact: inner_norm_sqr.
rewrite eqn; split.
- move=> k; apply: (@norm_class_bilinear R E E E R^o N N N abs GN GN GN GA
    setT j j B k _ (cj k) (cj k)).
  split; first exact (inner_bilinear hB).
  by exists 1; split=> //; exact: ler01.
move=> x; have d := @norm_differential_bilinear_product R E E E R^o N N N abs GN GN GN GA
  B (inner_bilinear hB) 1 setT j j x Id Id ler01 bound (dj x) (dj x).
eexists; split; first exact d.
move=> v; change (B v (j x) + B (j x) v = 2*B (j x) v).
by rewrite (inner_symmetric hB v); ring.
Qed.
(** Source for [aer_radius_profile]: blueprint lt:monotonicity,
    eq:lt:mon:derivative and the following display. *)
Theorem aer_radius_profile (g dg : R -> R) :
  allard_slice_smooth g dg ->
  norm_class_all_orders GN GA setT (fun x => g (u x)) /\
  exists L : E -> H, is_norm_class_one_field N abs setT (fun x => g (u x)) L /\
    forall x v, L x v = (2*dg (u x))*B (j x) v.
Proof.
move=> [smooth diff].
have [cu du] := aer_radius_square_smooth.
have class j0 := @norm_class_compose_on R E R^o R^o N abs abs GN GA GA
  setT setT u g j0 (fun _ _ => I) (cu j0) (smooth j0).
split; first exact class.
have [L dl] := (@norm_class_firstP R E R^o N abs GN GA setT _).1 (class 1%N).
exists L; split=> // x v.
have [M [dm rule]] := du x.
have d := @norm_differential_compose_on R E R^o R^o N abs abs GN GA GA setT setT
  u g x M (coef (dg (u x))) (fun _ _ => I) dm (diff _).
rewrite (norm_differential_unique GN GA (norm_class_one_differential dl I) d) hom_compE rule.
change (2 * B (j x) v * dg (u x) = 2*dg (u x)*B (j x) v); ring.
Qed.

(** Source for [aer_radius_cutoff]: blueprint lt:monotonicity,
    eq:lt:mon:derivative. *)
Lemma aer_radius_cutoff (f df : R -> R) (c : R) :
  allard_slice_smooth f df ->
  norm_class_all_orders GN GA setT (fun x => f (c*u x)) /\
  exists L : E -> H, is_norm_class_one_field N abs setT (fun x => f (c*u x)) L /\
    forall x v, L x v = 2*(df (c*u x)*c)*B (j x) v.
Proof.
move=> sf; apply: (@aer_radius_profile (fun t => f (c*t)) (fun t => df (c*t)*c)).
apply: (allard_slice_smooth_ext (allard_slice_smooth_comp
  (allard_slice_smooth_affine c 0) sf)); by move=> t; rewrite addr0.
Qed.
End RadiusSquare.
