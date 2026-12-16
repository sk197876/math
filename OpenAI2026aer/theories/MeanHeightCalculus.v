(** OpenAI (2026), Lemma 2.1 and Proposition 8.4.
    Derivatives of the factors in the mean value test. *)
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
From Federer Require Import NormClassOneActualField DifferentialGradientUP
  NormClassOneRestriction TensorUP.
From OpenAI2026aer Require Import HeightCalculus RadiusSquare.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanHeightCalculus.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom E R^o).
Variable U : set X.

(** Source for [aer_scalar_field_product]: Federer (1969),
    3.1.11, pp. 220–222. The product rule for the scalar factors
    in the test for eq:in:highermoment. *)
Lemma aer_scalar_field_product (f g : E -> R) (F G : E -> H) :
  is_norm_class_one_field N abs U f F ->
  is_norm_class_one_field N abs U g G ->
  exists L : E -> H, is_norm_class_one_field N abs U (fun x => f x*g x) L /\
    forall x v, U x -> L x v = F x v*g x + f x*G x v.
Proof.
move=> df dg.
have cf := (@norm_class_firstP R E R^o N abs GN GA U _).2 (ex_intro _ _ df).
have cg := (@norm_class_firstP R E R^o N abs GN GA U _).2 (ex_intro _ _ dg).
have [L dl] := (@norm_class_firstP R E R^o N abs GN GA U _).1
  (norm_class_scalar_product cf cg).
exists L; split=> // x v ux.
have rule := norm_differential_scalar_product GN GA
  (norm_class_one_differential df ux) (norm_class_one_differential dg ux).
rewrite (norm_differential_unique GN GA (norm_class_one_differential dl ux) rule).
by rewrite /scalar_vector_product_linear_term (linD (hom_eval_linear _))
  hom_compE (linZ (hom_eval_linear _)).
Qed.

(** Source for [aer_scalar_field_factor]: Federer (1969),
    3.1.11, pp. 220–222. *)
Lemma aer_scalar_field_factor (c : R) (g : E -> R) (G : E -> H) :
  is_norm_class_one_field N abs U g G ->
  exists L : E -> H, is_norm_class_one_field N abs U (fun x => c*g x) L /\
    forall x v, U x -> L x v = c*G x v.
Proof.
move=> dg.
have cg := (@norm_class_firstP R E R^o N abs GN GA U _).2 (ex_intro _ _ dg).
have inside x (ux : U x) := (norm_class_continuous cg ux).1.
have dc : is_norm_class_one_field N abs U (fun _ => c) (fun _ => 0).
  apply: (@norm_class_one_actual_field R E R^o N abs GN GA U _ _
    ((@norm_class_firstP R E R^o N abs GN GA U _).1
      (norm_class_constant GN GA c 1%N inside))).
  move=> x ux; exact (norm_differential_constant GN GA c (inside x ux)).
have [L [dl rule]] := aer_scalar_field_product dc dg.
exists L; split=> // x v ux.
by rewrite (rule _ _ ux) (lin0 (hom_eval_linear _)) mul0r add0r.
Qed.

(** Source for [aer_vector_field_sum]: Federer (1969),
    3.1.11, pp. 220–222. *)
Lemma aer_vector_field_sum (f g : E -> E) (F G : E -> Hom E E) :
  is_norm_class_one_field N N U f F ->
  is_norm_class_one_field N N U g G ->
  is_norm_class_one_field N N U (fun x => f x+g x) (fun x => F x+G x).
Proof.
move=> df dg.
have cf := (@norm_class_firstP R E E N N GN GN U _).2 (ex_intro _ _ df).
have cg := (@norm_class_firstP R E E N N GN GN U _).2 (ex_intro _ _ dg).
apply: (@norm_class_one_actual_field R E E N N GN GN U _ _
  ((@norm_class_firstP R E E N N GN GN U _).1 (norm_class_add cf cg))).
move=> x ux; exact (norm_differential_add GN
  (norm_class_one_differential df ux) (norm_class_one_differential dg ux)).
Qed.

(** Source for [aer_radial_vector_field]: blueprint lt:monotonicity,
    following eq:lt:mon:derivative. *)
Lemma aer_radial_vector_field (a : E) :
  (forall x, U x -> norm_domain_interior N U x) ->
  is_norm_class_one_field N N U (fun x => x-a) (fun _ => hom_of_linear (linear_id E)).
Proof.
move=> op.
have [cg dg] := @aer_displacement_smooth R n a.
have reg := @norm_class_one_actual_field R E E N N GN GN setT (fun x => x-a)
  (fun _ => hom_of_linear (linear_id E))
  ((@norm_class_firstP R E E N N GN GN setT _).1 (cg 1%N))
  (fun x _ => dg x).
exact (norm_class_one_field_open_restriction (fun _ _ => I) op reg).
Qed.

End MeanHeightCalculus.
