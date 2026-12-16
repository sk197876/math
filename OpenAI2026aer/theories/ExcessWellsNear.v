(** OpenAI (2026), Section 5.3 and Proposition 5.4.
    The derivative error in a separated group. *)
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
  ExcessWells ExcessWellsRate ExcessWellsPure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessWellsNear.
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
Variable s : R.
Local Notation M := (@aer_excess_moment R n s).
Local Notation D := (@aer_excess_linear R n s).
Local Notation rate := (@aer_excess_moment_rate R n s).
Variable W : seq E.
Hypotheses (sp : 0 < s) (uq : uniq W).

(** Source for [aer_excess_wells_near]: blueprint
    eq:ex:multiplier-bounds and eq:ex:transition.
    The separation radius may be the smaller of
    the current scale and the least gap. *)
Theorem aer_excess_wells_near (b z w : E) (r e : R) :
    b \in W -> 0 <= r <= s -> e <= 1/2 ->
    N (z-b) <= e*r ->
    (forall p, p \in W -> p != b -> r <= N (p-b)) ->
    N (D W z w-w) <= 10*(size W)%:R*(4*e^+2)*N w.
Proof.
move=> wb /andP[rn rs] small near gap.
have ep := le_trans (inner_norm_nonnegative hB _) near.
have low : 0 <= r/2 by lra.
have hi : N (z-b) <= r/2.
  by apply: (le_trans near); have := ler_wpM2r rn small; lra.
have cap : (r/2)^+2 <= s^+2 by apply: (lerXn2r 2 low (ltW sp)); lra.
have size0 : N (z-b)^+2 <= 4*e^+2*(r/2)^+2.
  apply: (le_trans (lerXn2r 2 (inner_norm_nonnegative hB _) ep near)).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; field.
apply: (@aer_excess_well_pure R n s sp W z w b ((r/2)^+2) (4*e^+2)
  uq wb (mulr_ge0 (ler0n R 4) (sqr_ge0 _)) cap size0).
move=> p wp ne.
apply: (lerXn2r 2 low (inner_norm_nonnegative hB _)).
have le := gap p wp ne.
have tri := inner_norm_triangle hB (p-z) (z-b).
rewrite -addrA addKr -[p-z]opprB inner_normN in tri.
by lra.
Qed.

(** Source for [aer_excess_moment_rate_small]: blueprint
    eq:ex:moment-derivative. A pointwise upper bound on
    the moment controls its time derivative by a multiple
    of the same moment. *)
Theorem aer_excess_moment_rate_small (z : E) e :
    M W z <= e*s^+2 -> s*rate W z <= 2*e*M W z.
Proof.
move=> bound.
rewrite (@aer_excess_moment_rate_value R n W z s sp).
apply: (ler_wpM2r (@aer_excess_moment_nonnegative R n s W z)).
by apply: (ler_wpM2l (ler0n R 2)); rewrite ler_pdivrMr ?exprn_gt0.
Qed.

(** Source for [aer_excess_moment_rate_upper]: blueprint eq:ex:moment-derivative. *)
Theorem aer_excess_moment_rate_upper (z : E) :
    0 <= s*rate W z <= 2*s^+2.
Proof.
have le := (@aer_excess_well_upper R n s sp W z uq).1.
apply/andP; split.
- rewrite /aer_excess_moment_rate.
  exact (mulr_ge0 (ltW sp) (mulr_ge0 (divr_ge0 (ler0n R 2)
    (ltW (exprn_gt0 3 sp))) (sqr_ge0 _))).
apply: (le_trans (@aer_excess_moment_rate_small z 1 (ltac:(by rewrite mul1r)))).
by rewrite mulr1; exact (ler_wpM2l (ler0n R 2) le).
Qed.
End ExcessWellsNear.
