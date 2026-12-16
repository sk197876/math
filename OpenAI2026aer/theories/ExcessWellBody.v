(** OpenAI (2026), Section 5.3.
    A neighbourhood in which the clipped moment is nearly quadratic. *)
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
From OpenAI2026aer Require Import HeightCalculus ExcessMix
  ExcessMixVector ExcessMixLinear ExcessField ExcessMixCompose ExcessWells
  ExcessWellsPure ExcessWellsField ExcessWellsRate ExcessWellsNear ExcessMultiplier.
From Federer Require Import EuclideanHomOperator HomOperatorNorm FiniteCoordinates HomSpaceTopology.
From Federer Require Import InnerConvex InnerNormDifferential
  NormDifferentialConvexBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessWellBody.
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
Local Notation V := (@aer_excess_vector R n s).
Local Notation D := (@aer_excess_linear R n s).
Local Notation vec := (@aer_excess_field R n E N).
Local Notation sc := (@aer_excess_field R n R^o abs).


Variables (W : seq E) (F : E -> H) (L : E -> T).
Local Notation U z := (M W z).
Local Notation v z := (2 *: V W z).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation basis := (@coordinate_basisP R n).


(** Source for [aer_excess_near_well]: blueprint
    eq:ex:multiplier-bounds and eq:ex:transition.
    The gap is allowed to depend on the chosen well. *)
Definition aer_excess_near_well (e : R) z :=
  exists b r, [ /\ b \in W, 0 <= r <= s, N (z-b) <= e*r &
    forall p, p \in W -> p != b -> r <= N (p-b) ].

Variables (e : R) (q : nat).
Hypotheses (sp : 0 < s) (s1 : s <= 1) (uq : uniq W)
  (smooth : @aer_excess_multiplier R n s W F L).

(** Source for [aer_excess_well_test]: blueprint eq:ex:moment
    and eq:ex:multiplier-bounds. The four bounds apply
    everywhere on the normal coordinate space. *)
Theorem aer_excess_well_test z :
    [ /\ 0 <= U z <= s^+2, N (v z) <= 2,
      N (v z)^+2 <= 4*U z & ON (L z) <= 12 ].
Proof.
have [first second third _ _] := @aer_excess_multiplier_bounds R n s W sp uq F L smooth z.
split=> //.
- by rewrite (@aer_excess_moment_nonnegative R n s W z)
    (@aer_excess_well_upper R n s sp W z uq).1.
exact (le_trans second (ler_piMr (ler0n R 2) s1)).
Qed.

(** Source for [aer_excess_well_quadratic]: blueprint eq:ex:transition.
    The number q bounds the number of distinct wells. *)
Theorem aer_excess_well_quadratic z :
    (size W <= q)%N -> e <= 1/2 -> aer_excess_near_well e z ->
    forall w, N (L z w-2 *: w) <= 2*(10*q%:R*(4*e^+2))*N w.
Proof.
move=> size0 small [b [r [inside bound close gap]]] w.
have le : (size W)%:R <= (q%:R : R) by rewrite ler_nat.
apply: (le_trans (@aer_excess_multiplier_near R n s W sp uq F L smooth
  b z r e inside bound small close gap w)).
exact (ler_wpM2r (inner_norm_nonnegative hB w) (ler_wpM2l (ler0n R 2)
  (ler_wpM2r (mulr_ge0 (ler0n R 4) (sqr_ge0 e)) (ler_wpM2l (ler0n R 10) le)))).
Qed.

(** Source for [aer_excess_single_well]: blueprint ex:new-multipliers.
    The same clipped multiplier handles the one-well case,
    with no transition from a second well. *)
Lemma aer_excess_single_well b z :
    W = [:: b] -> N (z-b) <= e*s -> aer_excess_near_well e z.
Proof.
move=> eqn close; exists b,s; split=> //.
- by rewrite eqn mem_head.
- by rewrite (ltW sp) lexx.
by rewrite eqn=> p; rewrite in_cons in_nil orbF=> ->.
Qed.
End ExcessWellBody.
