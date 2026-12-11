(** Giusti (2003), Lemma 3.4, pp. 95–96. Folding in the normal
    coordinate preserves the Lipschitz bound of the approximants. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormDifferentialUP NormOpenDomainLaws
  NormRegularity OrthogonalMaps ClassOneWeakHarmonic MeasureUP MeasureRestriction MeasureIntegralUP
  Distributions SymmetricMonomialTuples.
From GT2001 Require Import SobolevLipschitzProduct WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryReflectionGeometry.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryReflectionLipschitz.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation Q := (@giusti_3_4_flat_reflection R n).
Local Notation fold := (@giusti_3_4_flat_fold R n).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation ball := [set x : E | NX x < r].
Local Notation upper := [set x : E | NX x < r /\ 0 <= x ord0].
Local Notation mu := (measure_restrict Leb ball).
Local Notation hU x := (@norm_open_ball_domain_interior R X NX GX 0 r x).

Lemma giusti_3_4_fold_upper (x : E) : ball x -> upper (fold x).
Proof.
move=> hx; split.
- change (is_true (NX (fold x)<r)).
  rewrite /giusti_3_4_flat_fold; case: ifP=> // _.
  by rewrite (@orthogonal_map_norm R X X (@euclidean_inner_product R m) (@euclidean_inner_product R m)
    hX hX Q (@giusti_3_4_flat_reflection_orthogonal R n)).
by rewrite giusti_3_4_flat_fold_coordinate eqxx normr_ge0.
Qed.

Theorem giusti_3_4_even_lipschitz_approximation (v : X -> R^o) (M L : R) :
  0 <= L -> (forall x, upper x -> `|v x| <= M) ->
  (forall x y, upper x -> upper y -> `|v x-v y| <= L*NX (x-y)) ->
  (forall x, ball x -> `|v (fold x)| <= M) /\
  forall x y, ball x -> ball y -> `|v (fold x)-v (fold y)| <= L*NX (x-y).
Proof.
move=> hL hM hLip; split.
- by move=> x hx; exact: (@hM _ (giusti_3_4_fold_upper hx)).
move=> x y hx hy.
apply: le_trans (@hLip _ _ (giusti_3_4_fold_upper hx) (giusti_3_4_fold_upper hy)) _.
exact: (@ler_wpM2l R L hL _ _ (@giusti_3_4_flat_fold_distance R n x y)).
Qed.
End BoundaryReflectionLipschitz.
