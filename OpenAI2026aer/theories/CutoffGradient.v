(** OpenAI (2026), Lemma 2.10. The normal test uses the full
    spatial gradient of the localised Gaussian. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormDifferentialScalarProduct InnerMetric InnerNorm InnerCauchy
  InnerNormInequalities GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws TraceDefinition TraceCyclic HomInnerCoordinates
  HomInnerTrace OrthonormalFamilies FiniteCoordinates EuclideanHomOperator
  HomSpaceTopology HomNormBound RealMetricBackground DifferentialGradientUP
  DifferentialGradient.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors.
From OpenAI2026aer Require Import GaussianKernel GaussianDifferentiation GaussianField GaussianTrace
  GaussianCutoff GaussianTail.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section CutoffGradient.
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

Variables (K : set X) (h : R) (f eta : X -> R) (df : V -> Hom V R^o).
Hypothesis cut : aer_chart_cutoff x K h f eta df.
Local Notation gg := (aer_local_gaussian x s f).

(** Source for [aer_cutoff_gradient]: blueprint lt:new-chart-tail.
    The gradient vector has the same bound as the differential. *)
Lemma aer_cutoff_gradient :
  exists b : V -> V, forall y,
    (forall v, df y v = B (b y) v) /\ N (b y) <= eta y.
Proof.
have space : differential_gradient_space hB.
  left; exists m, (@coordinate_basis R m); exact basis.
have diff y := @norm_class_one_differential R V R^o N abs setT f df
  (aer_cutoff_regular cut) y I.
pose b y := norm_gradient space (diff y).
have eqn y v : df y v = B (b y) v by rewrite (inner_symmetric hB); exact (norm_gradient_pairing space (diff y) v).
exists b=> y; split; first exact (eqn y).
have le := aer_cutoff_differential cut y (b y).
rewrite eqn -(inner_norm_sqr hB) (ger0_norm (sqr_ge0 _)) expr2 in le.
case: (ltP 0 (N (b y)))=> p.
- by rewrite (ler_pM2r p) in le.
exact (le_trans p (aer_cutoff_positive cut y)).
Qed.

(** Source for [aer_local_gaussian_gradient]: blueprint
    eq:lt:height-gaussian. The second summand of the differential
    gives the flux that cancels against the horizontal test. *)
Lemma aer_local_gaussian_gradient :
  exists (L : V -> Hom V R^o) (b : V -> V),
    [ /\ is_norm_class_one_field N abs setT gg L,
      forall y, N (b y) <= eta y &
      forall y v, L y v = B (G y *: b y - (gg y/s) *: u y) v ].
Proof.
destruct aer_cutoff_gradient as [b law].
destruct (aer_gaussian_gradient x s) as [cg [dg [fg rule]]].
have cf := (@norm_class_firstP R V R^o N abs GN GA setT f).2
  (ex_intro _ _ (aer_cutoff_regular cut)).
have cl := norm_class_scalar_product cf (cg 1%N).
have [L dl] := (@norm_class_firstP R V R^o N abs GN GA setT gg).1 cl.
exists L,b; split=> //; first exact (fun y => (law y).2).
move=> y v.
have prod := norm_differential_scalar_product GN GA
  (norm_class_one_differential (aer_cutoff_regular cut) (a:=y) I)
  (norm_class_one_differential fg I).
rewrite (norm_differential_unique GN GA (norm_class_one_differential dl I) prod).
change (df y v * G y + f y * dg y v = B (G y *: b y - (gg y/s) *: u y) v).
rewrite (law y).1 rule [RHS](bilBl hb) /aer_gaussian_direction !(inner_scalel hB) /aer_local_gaussian -exprVn expr2.
ring.
Qed.
End CutoffGradient.
