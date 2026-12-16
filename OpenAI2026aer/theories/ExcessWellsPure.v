(** OpenAI (2026), Section 5.3.
    Comparison with one well near the represented group. *)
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
  ExcessMixVector ExcessMixLinear ExcessWells.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessWellsPure.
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
Local Notation sq b z := (N (z-b)^+2).
Local Notation M := (@aer_excess_moment R n s).
Local Notation V := (@aer_excess_vector R n s).
Local Notation D := (@aer_excess_linear R n s).
Hypothesis sp : 0 < s.

(** Source for [aer_excess_well_pure]: blueprint
    eq:ex:multiplier-bounds and eq:ex:transition.
    If the nearest squared distance is at most e times
    every other squared distance and the squared radius,
    the derivative error is at most ten times e per well. *)
Theorem aer_excess_well_pure (W : seq E) z w b (r e : R) :
    uniq W -> b \in W -> 0 <= e -> r <= s^+2 ->
    sq b z <= e*r ->
    (forall p, p \in W -> p != b -> r <= sq p z) ->
    N (D W z w-w) <= 10*(size W)%:R*e*N w.
Proof.
move=> uq wb en rs near far.
elim: W uq wb far=> [|p U ih] // uq wb far.
have [outside distinct] := andP uq.
have pos := @aer_excess_well_denominator R n s sp p U z uq.
have nn := @aer_excess_moment_nonnegative R n s U z.
have n0 := sqr_ge0 (N (z-p)).
have [_ first next] := @aer_excess_mix_linear_bounds R n (M U z) (sq p z) (V U z)
  (z-p) (D U z) nn n0 pos (@aer_excess_vector_bound R n s sp U z distinct)
  (lexx _) w (@aer_excess_linear_bound R n s sp U z w distinct).
have nw := inner_norm_nonnegative hB w.
case: (eqVneq p b)=> [same|ne].
- subst p.
  have exterior c (hc : c \in U) : r <= sq c z.
    have ne : c != b by apply/eqP=> eqn; subst c; rewrite hc in outside.
    by apply: far=> //; rewrite in_cons hc orbT.
  have low := @aer_excess_well_lower R n s sp U z r distinct rs exterior.
  have bound : sq b z/(M U z+sq b z) <= (size U).+1%:R*e.
    rewrite ler_pdivrMr //.
    apply: (le_trans near).
    apply: (le_trans (ler_wpM2l en low)).
    rewrite mulrCA mulrA.
    exact (ler_wpM2l (mulr_ge0 (ler0n R _) en) (ltac:(by rewrite lerDl) :
      M U z <= M U z+sq b z)).
  apply: (le_trans first); rewrite [10*_*e](_ : _ = 10*((size U).+1%:R*e));
    last by rewrite /= mulrA.
  exact (ler_wpM2r nw (ler_wpM2l (ler0n R 10) bound)).
have ub : b \in U by rewrite in_cons eq_sym (negPf ne) in wb.
have prev := ih distinct ub (fun c hc => far c (ltac:(by rewrite in_cons hc orbT))).
have low := far p (mem_head _ _) ne.
have bound : M U z/(M U z+sq p z) <= e.
  rewrite ler_pdivrMr //.
  apply: (le_trans ((@aer_excess_well_upper R n s sp U z distinct).2 b ub)).
  apply: (le_trans near); apply: (ler_wpM2l en).
  by apply: (le_trans low); rewrite lerDr.
apply: (le_trans next).
apply: (le_trans (lerD prev (ler_wpM2r nw (ler_wpM2l (ler0n R 10) bound)))).
by rewrite /= -[(size U).+1%:R]natr1 le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_excess_well_derivative]: blueprint eq:ex:multiplier-bounds. *)
Theorem aer_excess_well_derivative (W : seq E) z w :
    uniq W -> N (D W z w) <= 6*N w.
Proof.
move=> uq.
have le := @aer_excess_linear_bound R n s sp W z w uq.
have tri := inner_norm_triangle hB (D W z w-w) w.
by rewrite subrK in tri; lra.
Qed.
End ExcessWellsPure.
