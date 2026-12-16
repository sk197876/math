(** OpenAI (2026), Lemmas 2.9 and 2.10. Spatial differentiation and
    the contribution of the transition of a fixed cut-off. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormDifferentialScalarProduct InnerMetric InnerNorm InnerCauchy
  InnerNormInequalities GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws TraceDefinition TraceCyclic HomInnerCoordinates
  HomInnerTrace OrthonormalFamilies FiniteCoordinates EuclideanHomOperator
  HomSpaceTopology HomNormBound RealMetricBackground.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors.
From OpenAI2026aer Require Import GaussianKernel GaussianDifferentiation GaussianField GaussianTrace
  GaussianCutoff GaussianTail.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section GaussianTransition.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation ON := (@euclidean_operator_norm R m m).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation line := (real_line_metric R).
Local Notation GA := (scalar_absolute_value_norm R).
Variables (x : X) (s : R).
Local Notation G := (@aer_gaussian R X x s m).
Local Notation u := (@aer_gaussian_direction R m x s).
Local Notation Y := (@aer_gaussian_field R m x s).

Variable h : R.
Local Notation tail := (@aer_gaussian_tail R m h s).
Local Notation rate := (@aer_gaussian_rate R X x m s).
Hypotheses (sp : 0 < s) (hn : 0 <= h).

(** Source for [aer_gaussian_gradient_tail]: blueprint eq:lt:chart-tail,
    with one spatial derivative. *)
Lemma aer_gaussian_gradient_tail (y : X) (L : Hom V R^o) :
  has_norm_differential N abs setT G y L -> h <= mdist x y ->
  forall v, `|L v| <= tail / s * N v.
Proof.
move=> dl far v.
have [_ [D [dd rule]]] := aer_gaussian_gradient x s.
have gp := aer_gaussian_positive x m sp y.
have ip : 0 < s^-1 by rewrite invr_gt0.
have scaled : D y v = -(G y * B (u y) v)/s.
  rewrite rule /aer_gaussian_direction (inner_scalel hB).
  by rewrite -exprVn expr2; ring.
rewrite (norm_differential_unique GN GA dl (norm_class_one_differential dd I))
  scaled normrM normrN normrM (gtr0_norm gp) (gtr0_norm ip) [leRHS]mulrAC (ler_pM2r ip).
apply: (le_trans (ler_wpM2l (ltW gp) (inner_cauchy hB _ _))).
rewrite mulrA.
apply: (ler_wpM2r (inner_norm_nonnegative hB v)).
apply: (le_trans _ (aer_gaussian_quadratic_tail m sp hn far)).
rewrite (aer_gaussian_direction_norm x y sp) (ler_pM2l gp).
have sq := sqr_ge0 (mdist x y/s - 1).
nra.
Qed.

Variables (K : set X) (f eta : X -> R) (df : V -> Hom V R^o).
Hypothesis cut : aer_chart_cutoff x K h f eta df.
Local Notation W := (aer_gaussian_weight x s).

(** Source for [aer_gaussian_transition_weight]: blueprint
    eq:lt:chart-tail. Retain the continuous majorant of the
    derivative to integrate only over the transition region. *)
Lemma aer_gaussian_transition_weight (y : X) :
  W eta y <= tail * eta y.
Proof.
rewrite /aer_gaussian_weight /aer_local_gaussian.
case: (ltP (mdist x y) h)=> [near|far].
- by rewrite (aer_cutoff_inside cut near).2 mul0r mul0r mulr0.
rewrite (aer_gaussian_direction_norm x y sp) -mulrA [leRHS]mulrC.
exact (ler_wpM2l (aer_cutoff_positive cut y)
  (aer_gaussian_quadratic_tail m sp hn far)).
Qed.
(** Source for [aer_gaussian_cutoff_tail]: blueprint eq:lt:chart-tail.
    These terms occur on removing the fixed cut-off from the
    kernel and its logarithmic derivative. *)
Lemma aer_gaussian_cutoff_tail (y : X) :
  `|G y - aer_local_gaussian x s f y| <= tail /\
  `|rate y - aer_local_rate x s f y| <= (1+m%:R)*tail.
Proof.
rewrite /aer_local_gaussian /aer_local_rate.
have tp := ltW (aer_gaussian_tail_positive m h sp).
case: (ltP (mdist x y) h)=> [near|far].
- rewrite (aer_cutoff_inside cut near).1 !mul1r !subrr !normr0.
  exact (conj tp (mulr_ge0 (addr_ge0 ler01 (ler0n R m)) tp)).
have [lo hi] := andP (aer_cutoff_values cut y).
have le a : `|a - f y * a| <= `|a : R|.
  rewrite -[a in a - _]mul1r -mulrBl normrM ger0_norm ?subr_ge0 //.
  apply: (ler_piMl (normr_ge0 _)); by rewrite lerBlDr lerDl.
split.
- apply: (le_trans (le (G y))); rewrite (gtr0_norm (aer_gaussian_positive x m sp y)).
  exact (aer_gaussian_kernel_tail m sp hn far).
exact (le_trans (le _) (aer_gaussian_rate_tail m sp hn far)).
Qed.
End GaussianTransition.
