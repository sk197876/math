(** OpenAI (2026), Section 5.3.
    Spatial differentials at the wells and between them. *)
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

From Allard Require Import AllardHomInnerProduct.
From OpenAI2026aer Require Import HeightCalculus ExcessField ExcessMix
  ExcessMixVector ExcessMixLinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessMixCompose.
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
Local Notation T := (Hom E E).
Local Notation mix := (@aer_excess_mix R).
Local Notation vec := (@aer_excess_field R n E N).
Local Notation sc := (@aer_excess_field R n R^o abs).

Local Lemma excess_field_square (f : E -> R) (F : E -> E -> R) :
    sc f F -> sc (fun x => f x^+2)
      (fun x y => F x y*f x+f x*F x y).
Proof.
move=> df.
have eqn : (fun x => f x^+2) = (fun x => f x*f x) by apply: funext=> x; rewrite expr2.
by rewrite eqn; exact (aer_excess_field_scalar_product df df).
Qed.

Variables (f : E -> R) (F : E -> E) (D : E -> E -> E) (b : E).
Local Notation g := (fun z : E => N (z-b)^+2).
Local Notation G := (fun z : E => z-b).
Local Notation u := (fun z => f z/(f z+g z)).
Local Notation v := (fun z => g z/(f z+g z)).
Local Notation m := (fun z => mix (f z) (g z)).
Local Notation V := (fun z =>
  @aer_excess_mix_vector R n (f z) (g z) (F z) (G z)).
Local Notation J := (fun z =>
  @aer_excess_mix_linear R n (f z) (g z) (F z) (G z) (D z)).
Local Notation df := (fun z w => 2*B (F z) w).
Local Notation dg := (fun z w => 2*B (G z) w).
Local Notation du := (fun z w => (df z w-u z*(df z w+dg z w))/(f z+g z)).
Local Notation dv := (fun z w => (dg z w-v z*(df z w+dg z w))/(f z+g z)).
Hypotheses (nn : forall z, 0 <= f z) (pos : forall z, 0 < f z+g z)
  (sf : sc f df).

Local Lemma excess_mix_weights : sc u du /\ sc v dv.
Proof.
have sg := @aer_excess_field_distance R n b.
have sh := @aer_excess_field_add R n R^o abs GA _ _ _ _ sf sg.
split; first exact (aer_excess_field_quotient sf sh pos).
exact (aer_excess_field_quotient sg sh pos).
Qed.

(** Source for [aer_excess_mix_gradient]: blueprint
    eq:ex:multiplier-bounds. The quotient rule has
    positive denominator even at a well. *)
Theorem aer_excess_mix_gradient : sc m (fun z w => 2*B (V z) w).
Proof.
have [L [dl rule]] := @aer_excess_field_scalar_product R n v f dv df
  excess_mix_weights.2 sf.
exists L; split=> // z w.
rewrite rule (@aer_excess_mix_derivative R (f z) (g z) (@nn z) (sqr_ge0 _)
  (@pos z) (df z w) (dg z w)).
by rewrite /aer_excess_mix_vector [in RHS](bilDl (inner_bilinear hB)) !(inner_scalel hB); ring.
Qed.

(** Source for [aer_excess_mix_hessian]: blueprint
    eq:ex:multiplier-bounds. Retain the derivative of
    half the gradient as a linear map in each direction. *)
Theorem aer_excess_mix_hessian : vec F D -> vec V J.
Proof.
move=> dF.
have first := @aer_excess_field_product R n E N GN _ _ _ _
  (excess_field_square excess_mix_weights.2) dF.
have second := @aer_excess_field_product R n E N GN _ _ _ _
  (excess_field_square excess_mix_weights.1) (@aer_excess_field_displacement R n b).
have [L [dl rule]] := @aer_excess_field_add R n E N GN _ _ _ _ first second.
exists L; split=> // z w.
rewrite rule.
exact (@aer_excess_mix_linear_rule R n (f z) (g z) (F z) (G z) (D z)
  (@nn z) (sqr_ge0 _) (@pos z) w (du z w) (dv z w) erefl erefl).
Qed.
End ExcessMixCompose.
