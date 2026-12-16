(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The product rule for the height test, with a positive
    constant added to the denominator. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom Bilinear InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerCauchy RealNormUP RealMetricBackground
  NormDifferentialUP NormHigherCurveDerivativeUP NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialLinear NormDifferentialArithmetic NormDifferentialDirectional
  NormDifferentialBilinearProduct NormRegularityBilinear NormBoundedBilinearUP
  NormDifferentialScalarProduct NormBoundedLinearTopology ProductInnerDifferential
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherScalarQuotient
  ScalarCoefficients RealCurveDerivativeUP RealCurvePolynomialDerivatives.
From Federer Require Import HomInner FiniteCoordinates.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardOrthogonalProjectors AllardFirstVariation AllardFirstVariationScalarProduct.
From OpenAI2026aer Require Import HeightCalculus RadialProjection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightProduct.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation H := (Hom E R^o).
Variable U : set X.
Variable m : nat.
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation G := (projection_grassmann R n m).
Local Notation P T := (set_val (T : G) : Hom E E).

(** Source for [aer_product_trace]: blueprint in:frequency,
    eq:in:heightidentity. *)
Theorem aer_product_trace (f : E -> R) (F : E -> H) (g : E -> E)
    (D : E -> Hom E E) :
  is_norm_class_one_field N abs U f F ->
  is_norm_class_one_field N N U g D ->
  exists L : E -> Hom E E, is_norm_class_one_field N N U (fun x => f x *: g x) L /\
    forall x (T : G), U x -> IP (L x) (P T) = f x*IP (D x) (P T) + F x (P T (g x)).
Proof.
move=> df dg.
have cf := (@norm_class_firstP R E R^o N abs GN GA U _).2 (ex_intro _ _ df).
have cg := (@norm_class_firstP R E E N N GN GN U _).2 (ex_intro _ _ dg).
have [L dl] := (@norm_class_firstP R E E N N GN GN U _).1 (norm_class_scalar_product cf cg).
exists L; split=> // x T ux.
have rule := norm_differential_scalar_product GN GN
  (norm_class_one_differential df ux) (norm_class_one_differential dg ux).
rewrite (norm_differential_unique GN GN (norm_class_one_differential dl ux) rule).
exact (@allard_first_variation_scalar_product_integrand R n m f g F D (x,T)).
Qed.

Variables (W : E -> E) (D : E -> Hom E E) (t : E -> R).
Variable eps : R.
Local Notation q x := ((N (W x))^+2).
Local Notation den x := (q x + eps).
Local Notation alpha x := (t x / den x).
Hypotheses (ep : 0 < eps) (dw : is_norm_class_one_field N N U W D)
  (dt : exists T0 : E -> H, is_norm_class_one_field N abs U t T0 /\
    forall x y, U x -> T0 x y = 2*B (W x) y).

(** Source for [aer_height_vector]: blueprint in:frequency,
    eq:in:heightidentity. Here W is rho times the ambient
    gradient of rho and t is the squared distance. *)
Definition aer_height_vector x := alpha x *: W x.

(** Source for [aer_height_vector_field]: blueprint in:frequency,
    following eq:in:heightidentity. Compute the derivative of
    the quotient before taking the tangential trace. *)
Theorem aer_height_vector_field :
  exists L : E -> Hom E E, is_norm_class_one_field N N U aer_height_vector L /\
    forall x (T : G), U x ->
    IP (L x) (P T) = alpha x * IP (D x) (P T) +
      (2*B (W x) (P T (W x)) - alpha x * (2*B (W x) (D x (P T (W x))))) / den x.
Proof.
have [T0 [st diff]] := dt.
have [Dq [sq dq]] := aer_square_field dw.
have pos x (_ : U x) : 0 < den x by apply: (lt_le_trans ep); rewrite lerDr sqr_ge0.
have [Da [sa da]] := aer_quotient_field st (aer_shift_field eps sq) pos.
have [L [dl rule]] := aer_product_trace sa dw.
exists L; split=> // x T ux.
by rewrite (rule _ _ ux) (da _ _ ux) (diff _ _ ux) (dq _ _ ux).
Qed.
Variable z : E -> E.
Hypothesis dz : exists Z : E -> H, is_norm_class_one_field N abs U (fun x => (N (z x))^+2) Z /\
  forall x y, U x -> Z x y = 2*B (z x) y.

(** Source for [aer_height_test]: blueprint in:frequency,
    eq:in:heightidentity. The scalar radial weight is applied
    after forming this field. *)
Definition aer_height_test x := (N (z x))^+2 *: aer_height_vector x.

(** Source for [aer_height_test_field]: blueprint in:frequency,
    eq:in:heightidentity. Neither the field nor its derivative
    depends on the plane T. *)
Theorem aer_height_test_field :
  exists L : E -> Hom E E, is_norm_class_one_field N N U aer_height_test L /\
    forall x (T : G), U x ->
    IP (L x) (P T) = (N (z x))^+2 *
      (alpha x * IP (D x) (P T) +
        (2*B (W x) (P T (W x)) - alpha x * (2*B (W x) (D x (P T (W x))))) / den x) +
      2 * alpha x * B (z x) (P T (W x)).
Proof.
have [Z [sz zp]] := dz.
have [Y [dy yp]] := aer_height_vector_field.
have [L [dl rule]] := aer_product_trace sz dy.
exists L; split=> // x T ux.
rewrite (rule _ T ux) (yp _ T ux) (zp _ _ ux).
by rewrite /aer_height_vector (linZ (hom_linear (P T))) (inner_scaler hB); ring.
Qed.
End HeightProduct.
