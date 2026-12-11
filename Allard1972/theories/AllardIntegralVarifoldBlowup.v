(** Allard (1972), 3.2(2), 3.5 and proof of 6.4.
    Translate and dilate each rectifiable set in the integral
    representation, retaining its original integer coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MeasureUP MeasureBasic MeasurePushforward MeasureScaleIntegral
  HausdorffMeasure NonnegativeSum NonnegativeSumScale.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardRectifiableVarifolds AllardRectifiableSeries AllardRectifiableSum
  AllardVarifoldBlowup AllardLocalVarifoldSimilarity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IntegralVarifoldBlowup.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation H := (@hausdorff_measure R X k).
Variable V : set GB -> \bar R.
Variables (a : X) (c : R).
Local Notation f := (allard_similarity c a).
Local Notation g := (allard_similarity_inverse c a).
Local Notation F := (@allard_bundle_similarity R n k c a).

Theorem allard_integral_varifold_blowup : 0 < c -> is_integral_varifold V ->
  is_integral_varifold (varifold_blowup V a c).
Proof.
move=> c0 [is_V [d [E [W [d0 rect_E is_W series]]]]].
have component i := rectifiable_varifold_components rect_E is_W i.
have rect_fE i : @is_locally_rectifiable_set R n k (f @` E i).
  split; first exact: (@allard_similarity_measurable R n k c a c0 (E i) (rect_E i).1).
  move=> K compact_K.
  have compact_gK : @compact X (g @` K).
    exact: (continuous_compact (continuous_subspaceT (@allard_similarity_inverse_continuous R n c a c0)) compact_K).
  have same : f @` E i `&` K = f @` (E i `&` g @` K).
    apply/seteqP; split=> z.
    - move=> [[x Ex <-] Kfx]; exists x=> //; split=> //.
      by exists (f x)=> //; rewrite allard_similarityK.
    - move=> [x [Ex [y Ky xy]] <-]; rewrite -xy in Ex *; split.
      + by exists (g y).
      + by rewrite allard_similarity_inverseK.
  rewrite same; exact: (@allard_similarity_rectifiable R n k c a c0 _ ((rect_E i).2 _ compact_gK)).
split; first exact: (@varifold_blowup_varifold R n k V a c is_V c0).
exists d, (fun i => f @` E i), (fun i => @set_varifold R n k (f @` E i)); split=> //.
- by move=> i; exact: set_varifold_set_varifold (rect_fE i).
- move=> B; rewrite (@allard_blowup_similarity R n k c a c0 V is_V)
    /measure_scale /measure_pushforward series.
  rewrite -nonnegative_sum_scale ?exprn_ge0 ?ltW //; last first.
    move=> i _; rewrite component.
    apply: mule_ge0; first by rewrite lee_fin ler0n.
    exact: (measure_nonnegative (@hausdorff_measure_is_measure R X k)).
  congr nonnegative_sum; apply: funext=> i.
  by rewrite component (@allard_similarity_set_varifold R n k c a c0) muleCA.
Qed.

End IntegralVarifoldBlowup.
