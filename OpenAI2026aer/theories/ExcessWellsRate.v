(** OpenAI (2026), Section 5.3.
    Variation of the clipped moment with the radius. *)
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

From OpenAI2026aer Require Import HeightCalculus ExcessMix
  ExcessWells ContactRegularDerivative.
From Federer Require Import RealCurveDerivativeAlgebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessMixRate.
Variable R : realType.
Local Notation diff := (@has_real_curve_derivative R).
Local Notation mix := (@aer_excess_mix R).

Local Lemma excess_constant (b x : R) : diff (fun _ => b) x 0.
Proof.
move=> e ep; exists 1; split; first exact ltr01.
by move=> h _; rewrite subrr mul0r subrr normr0.
Qed.

(** Source for [aer_excess_mix_rate]: blueprint eq:ex:moment.
    Only the first input depends on the radius. *)
Theorem aer_excess_mix_rate (a : R -> R) b s d :
    0 < a s+b -> diff a s d ->
    diff (fun t => mix (a t) b) s ((b/(a s+b))^+2*d).
Proof.
move=> pos da.
have der := aer_contact_derivative_add da (excess_constant b s).
rewrite addr0 in der.
have inv := real_curve_derivative_compose der
  (real_curve_reciprocal_actual_derivative (lt0r_neq0 pos)).
have out := real_curve_derivative_product (real_curve_derivative_scale b inv) da.
have eqn : b*(d*(-((a s+b)^-1)^+2))*a s+b*(a s+b)^-1*d =
    (b/(a s+b))^+2*d by field; exact (lt0r_neq0 pos).
by rewrite eqn in out.
Qed.
End ExcessMixRate.

Section ExcessWellsRate.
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
Local Notation diff := (@has_real_curve_derivative R).
Local Notation M := (@aer_excess_moment R n).
Local Notation sq b z := (N (z-b)^+2).

(** Source for [aer_excess_moment_rate]: blueprint eq:ex:moment.
    The ratio of the logarithmic derivative to
    the moment is twice the clipped height divided
    by the squared radius. *)
Definition aer_excess_moment_rate (s : R) (W : seq E) z :=
  (2/s^+3)*(M s W z)^+2.

(** Source for [aer_excess_moment_derivative]: blueprint
    eq:ex:moment and eq:ex:moment-derivative.
    The formula also holds when the height is a well. *)
Theorem aer_excess_moment_derivative (W : seq E) z s :
    0 < s -> uniq W ->
    diff (fun t => M t W z) s (aer_excess_moment_rate s W z).
Proof.
move=> sp uq; rewrite /aer_excess_moment_rate.
elim: W uq=> [|b U ih] uq.
- have eqn : (2/s^+3)*(s^+2)^+2 = 2%:R*s^+(2.-1) by field; exact (lt0r_neq0 sp).
  by rewrite /= eqn; exact (real_curve_power_actual_derivative s 2).
have pos := @aer_excess_well_denominator R n s sp b U z uq.
have der := @aer_excess_mix_rate R (fun t => M t U z) (sq b z) s _ pos
  (ih (andP uq).2).
have eqn : (sq b z/(M s U z+sq b z))^+2*(2/s^+3*(M s U z)^+2)
    = 2/s^+3*(M s (b :: U) z)^+2.
  by rewrite /= /aer_excess_mix; ring.
by rewrite eqn in der.
Qed.

(** Source for [aer_excess_moment_rate_value]: blueprint eq:ex:moment-derivative. *)
Lemma aer_excess_moment_rate_value (W : seq E) z s :
    0 < s -> s*aer_excess_moment_rate s W z =
      2*(M s W z/s^+2)*M s W z.
Proof.
by move=> sp; rewrite /aer_excess_moment_rate; field; exact (lt0r_neq0 sp).
Qed.
End ExcessWellsRate.
