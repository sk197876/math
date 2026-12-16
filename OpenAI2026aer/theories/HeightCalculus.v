(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The squared length and the regularised reciprocal in the
    height test. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightCalculus.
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

(** Source for [aer_square_field]: blueprint in:frequency,
    eq:in:heightidentity. *)
Theorem aer_square_field (g : E -> E) (D : E -> Hom E E) :
  is_norm_class_one_field N N U g D ->
  exists L : E -> H, is_norm_class_one_field N abs U (fun x => (N (g x))^+2) L /\
    forall x y, U x -> L x y = 2*B (g x) (D x y).
Proof.
move=> dg.
have cg := (@norm_class_firstP R E E N N GN GN U g).2 (ex_intro _ _ dg).
have bound (x y : E) : `|B x y| <= 1*(N x*N y) by rewrite mul1r; exact: inner_cauchy.
have eqn : (fun x => (N (g x))^+2) = (fun x => B (g x) (g x)).
  by apply: funext=> x; exact: inner_norm_sqr.
have bb : norm_bounded_bilinear N N abs B.
  split; first exact (inner_bilinear hB).
  by exists 1; split=> //; exact: ler01.
have smooth := @norm_class_bilinear R E E E R^o N N N abs GN GN GN GA
  U g g B 1 bb cg cg.
have [L dl] := (@norm_class_firstP R E R^o N abs GN GA U _).1 smooth.
exists L; rewrite eqn; split=> // x y ux.
have d := norm_class_one_differential dg ux.
have rule := @norm_differential_bilinear_product R E E E R^o N N N abs GN GN GN GA
  B (inner_bilinear hB) 1 U g g x (D x) (D x) ler01 bound d d.
rewrite (norm_differential_unique GN GA (norm_class_one_differential dl ux) rule).
change (B (D x y) (g x) + B (g x) (D x y) = 2*B (g x) (D x y)).
by rewrite (inner_symmetric hB (D x y)); ring.
Qed.

(** Source for [aer_shift_field]: blueprint in:frequency,
    eq:in:heightidentity. The increment of a positive constant
    has zero differential. *)
Lemma aer_shift_field (g : E -> R) (D : E -> H) (e : R) :
  is_norm_class_one_field N abs U g D ->
  is_norm_class_one_field N abs U (fun x => g x+e) D.
Proof.
move=> dg.
have cg := (@norm_class_firstP R E R^o N abs GN GA U _).2 (ex_intro _ _ dg).
have inside x (ux : U x) := (norm_class_continuous cg ux).1.
have ce := norm_class_constant GN GA e 1%N inside.
split; first exact: norm_class_continuous (norm_class_add cg ce).
- move=> x ux.
  have d := norm_differential_add GA (norm_class_one_differential dg ux)
    (norm_differential_constant GN GA e (inside x ux)).
  by rewrite addr0 in d.
exact: (norm_class_one_continuity dg).
Qed.
(** Source for [aer_quotient_field]: blueprint in:frequency,
    eq:in:heightidentity. Differentiate the quotient before
    letting the regularising constant tend to zero. *)
Lemma aer_quotient_field (f g : E -> R) (F G : E -> H) :
  is_norm_class_one_field N abs U f F ->
  is_norm_class_one_field N abs U g G ->
  (forall x, U x -> 0 < g x) ->
  exists L : E -> H, is_norm_class_one_field N abs U (fun x => f x/g x) L /\
    forall x y, U x -> L x y = (F x y - (f x/g x)*G x y)/g x.
Proof.
move=> df dg pos.
have cf := (@norm_class_firstP R E R^o N abs GN GA U _).2 (ex_intro _ _ df).
have cg := (@norm_class_firstP R E R^o N abs GN GA U _).2 (ex_intro _ _ dg).
have nz x (ux : U x) := lt0r_neq0 (pos x ux).
have cr : norm_class GN GA U (fun x => (g x)^-1) 1%N.
  exact (norm_class_higher_scalar_reciprocal GN
    (fun j => @ContinuousMultilinear.laws R j E R^o N abs GN GA) nz cg).
have cp := norm_class_scalar_product cf cr.
have [L dl] := (@norm_class_firstP R E R^o N abs GN GA U _).1 cp.
exists L; split=> // x y ux.
have dr := @norm_differential_compose_on R E R^o R^o N abs abs GN GA GA
  U setT g (fun t => t^-1) x (G x) (coef (-(((g x)^-1)^+2))) (fun _ _ => I)
  (norm_class_one_differential dg ux)
  (real_curve_derivative_full_differential (real_curve_reciprocal_actual_derivative (nz x ux))).
have rule := norm_differential_scalar_product GN GA (norm_class_one_differential df ux) dr.
rewrite (norm_differential_unique GN GA (norm_class_one_differential dl ux) rule).
rewrite /scalar_vector_product_linear_term (linD (hom_eval_linear _))
  (linZ (hom_eval_linear _)) !hom_compE.
change (F x y*(g x)^-1+f x*(G x y * -(((g x)^-1)^+2)) =
  (F x y - f x/g x*G x y)/g x).
ring.
Qed.
End HeightCalculus.
