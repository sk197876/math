(** OpenAI (2026), Section 5.3.
    A smooth pair of tests with quantitative bounds on the
    derivative and on its restriction near a well. *)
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
  ExcessWellsPure ExcessWellsField ExcessWellsRate ExcessWellsNear.
From Federer Require Import EuclideanHomOperator HomOperatorNorm FiniteCoordinates HomSpaceTopology.
From Federer Require Import InnerConvex InnerNormDifferential
  NormDifferentialConvexBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessMultiplier.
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

(** Source for [aer_excess_multiplier]: blueprint eq:ex:multiplier-bounds.
    The scalar derivative is twice the vector field. *)
Record aer_excess_multiplier : Prop := {
  aer_excess_multiplier_smooth : is_norm_class_one_field N abs setT (M W) F;
  aer_excess_multiplier_regular : is_norm_class_one_field N N setT (fun z => v z) L;
  aer_excess_multiplier_gradient : forall z w, F z w = B (v z) w;
  aer_excess_multiplier_hessian : forall z w, L z w = 2 *: D W z w
}.

End ExcessMultiplier.

Section ExcessMultiplierBounds.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation H := (Hom E R^o).
Local Notation T := (Hom E E).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation basis := (@coordinate_basisP R n).
Variables (s : R) (W : seq E).
Local Notation M := (@aer_excess_moment R n s W).
Local Notation V := (@aer_excess_vector R n s W).
Local Notation D := (@aer_excess_linear R n s W).
Local Notation v z := (2 *: V z).
Hypotheses (sp : 0 < s) (uq : uniq W).

(** Source for [aer_excess_multiplier_exists]: blueprint
    ex:new-multipliers. Distinctness suffices for smoothness. *)
Theorem aer_excess_multiplier_exists :
    exists F L, @aer_excess_multiplier R n s W F L.
Proof.
have [F [L [first second eqn eqn1]]] := @aer_excess_wells_gradient R n s sp W uq.
by exists F,L; constructor.
Qed.

Variables (F : E -> H) (L : E -> T).
Hypothesis smooth : @aer_excess_multiplier R n s W F L.

(** Source for [aer_excess_multiplier_bounds]: blueprint
    eq:ex:multiplier-bounds. The constants do not depend on
    the number of wells or the distances between them. *)
Theorem aer_excess_multiplier_bounds z :
    [ /\ N (v z)^+2 <= 4*M z, N (v z) <= 2*s, ON (L z) <= 12,
      forall w, `|F z w| <= N (v z)*N w &
      forall w, N (L z w-2 *: w) <= 10*N w ].
Proof.
have vec := @aer_excess_vector_bound R n s sp W z uq.
have le := le_trans vec (@aer_excess_well_upper R n s sp W z uq).1.
have cap := ler_wsqrtr le.
rewrite !sqrtr_sqr (ger0_norm (inner_norm_nonnegative hB _)) (gtr0_norm sp) in cap.
split.
- rewrite inner_normZ (ger0_norm (ler0n R 2)) exprMn.
  by rewrite -natrX; exact (ler_wpM2l (ler0n R 4) vec).
- by rewrite inner_normZ (ger0_norm (ler0n R 2));
    exact (ler_wpM2l (ler0n R 2) cap).
- apply: (@hom_operator_norm_least R E E _ _ hB hB n _ basis _ _ (ler0n R 12))=> w.
  rewrite (aer_excess_multiplier_hessian smooth) inner_normZ (ger0_norm (ler0n R 2)).
  have le0 := ler_wpM2l (ler0n R 2) (@aer_excess_well_derivative R n s sp W z w uq).
  by rewrite mulrA -natrM in le0.
- by move=> w; rewrite (aer_excess_multiplier_gradient smooth); exact (inner_cauchy hB _ _).
move=> w; rewrite (aer_excess_multiplier_hessian smooth) -scalerBr inner_normZ
  (ger0_norm (ler0n R 2)).
have le0 := ler_wpM2l (ler0n R 2) (@aer_excess_linear_bound R n s sp W z w uq).
by rewrite mulrA -natrM in le0.
Qed.

(** Source for [aer_excess_multiplier_near]: blueprint
    eq:ex:transition. The loss is quadratic in the ratio of
    the distance to the chosen well and the gap. *)
Theorem aer_excess_multiplier_near (b z : E) (r e : R) :
    b \in W -> 0 <= r <= s -> e <= 1/2 ->
    N (z-b) <= e*r ->
    (forall p, p \in W -> p != b -> r <= N (p-b)) ->
    forall w, N (L z w-2 *: w) <= 2*(10*(size W)%:R*(4*e^+2))*N w.
Proof.
move=> inside r0 small close gap w.
rewrite (aer_excess_multiplier_hessian smooth) -scalerBr inner_normZ
  (ger0_norm (ler0n R 2)) -[leRHS]mulrA.
exact (ler_wpM2l (ler0n R 2) (@aer_excess_wells_near R n s W sp uq b z w r e
  inside r0 small close gap)).
Qed.
End ExcessMultiplierBounds.
