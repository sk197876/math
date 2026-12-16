(** OpenAI (2026), Lemma 7.2. Change of physical scale on the fitting cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric InnerNormTopologyAdapters
  MetricSubsetBackground MetricClosedBalls MeasureSupport MeasureUP MeasureBasic
  MeasurePushforward MeasureScaleIntegral MeasureAlmostUP MeasureAlmostBasic
  HausdorffMeasure PartialFunctionUP MetricDensities.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalVarifolds
  AllardLocalVarifoldOpenRestriction AllardLocalIntegralDensity
  AllardLocalVarifoldSimilarity.
From OpenAI2026aer Require Import TypicalPoints.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSimilarity.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space ip).
Local Notation N := (inner_norm ip).
Local Notation G := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation L U := (@metric_subset R G (pi @^-1` U)).
Variables (c : R) (a : E).
Hypothesis cp : 0 < c.
Local Notation f := (@allard_similarity R n c a).
Local Notation g := (@allard_similarity_inverse R n c a).
Variable U : set X.
Local Notation O := ((g : X -> X) @^-1` U).
Variable V : set (L U) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).

(** Source for [aer_failure_image]: blueprint
    eq:ce:physicalparameters. Use the inverse image
    under the inverse similarity as the new domain. *)
Lemma aer_failure_image x : O (f x) <-> U x.
Proof. by rewrite /O /= (allard_similarityK a cp). Qed.

(** Source for [aer_failure_open]: blueprint
    eq:ce:physicalparameters. *)
Lemma aer_failure_open : open U -> open O.
Proof.
move=> ou; rewrite openE=> x ox.
exact (@allard_similarity_inverse_continuous R n c a cp x U
  (open_nbhs_nbhs (conj ou ox))).
Qed.

Local Notation W := (@allard_local_similarity R n m c a U O aer_failure_image V).
Local Notation nu := (@local_varifold_weight R n m O W).

(** Source for [aer_failure_stationary]: blueprint
    eq:ce:physicalparameters. The two sides of the
    first variation estimate vanish. *)
Theorem aer_failure_stationary :
  open U -> is_local_integral_varifold V -> variation U = 0%E ->
  is_local_integral_varifold W /\ @allard_local_total_first_variation R n m O W O = 0%E.
Proof.
move=> ou iv zero.
have oo := aer_failure_open ou.
have iw := @allard_local_similarity_integral R n m c a cp U O aer_failure_image oo V iv.
split=> //.
have low := measure_nonnegative (allard_local_total_first_variation_is_measure iw.1) O.
have high := @allard_local_similarity_variation R n m c a cp U O aer_failure_image
  oo V O iv.1 oo.
have same : f @^-1` O = U by apply/seteqP; split=> x /aer_failure_image.
by rewrite same zero mule0 in high; apply/eqP; rewrite eq_le high low.
Qed.

(** Source for [aer_failure_weight]: blueprint
    eq:ce:limits. The weight acquires the m-th
    power of the ratio of the radii. *)
Lemma aer_failure_weight (A : set X) :
    nu (f @` A) = ((c^+m)%:E* mu A)%E.
Proof.
rewrite (allard_local_similarity_weight aer_failure_image).
have same : f @^-1` (f @` A) = A.
  by apply/seteqP; split=> x; [move=> [z az /(@can_inj _ _ f g
    (allard_similarityK a cp)) <-]|move=> ax; exists x].
by rewrite same.
Qed.

(** Source for [aer_failure_support]: blueprint
    eq:ce:limits. The dilation also carries the
    exceptional support point witnessing failure. *)
Lemma aer_failure_support x :
    measure_support nu (f x) <-> measure_support mu x.
Proof.
rewrite !measure_support_formula; split=> support [A [oa zero] ax]; apply: support.
- exists ((f : X -> X) @` A); last by exists x.
  split; last by rewrite aer_failure_weight zero mule0.
  rewrite (allard_similarity_image a cp) openE=> y hy.
  exact (@allard_similarity_inverse_continuous R n c a cp y A
    (open_nbhs_nbhs (conj oa hy))).
exists ((f : X -> X) @^-1` A); last exact ax.
split.
- rewrite openE=> y hy.
  exact (@allard_similarity_continuous R n c a cp y A (open_nbhs_nbhs (conj oa hy))).
have eqn : f @` (f @^-1` A) = A.
  apply/seteqP; split=> [y [z hz <-]|y ay] //.
  exists (g y); by rewrite /preimage /= (allard_similarity_inverseK a cp).
have value := aer_failure_weight (f @^-1` A).
rewrite eqn zero in value.
have hp := exprn_gt0 m cp.
have cancel := congr1 (fun t : \bar R => ((c^+m)^-1)%:E* t)%E value.
by rewrite /= mule0 muleA -EFinM mulVf ?(gt_eqF hp) // mul1e in cancel.
Qed.
End FailureSimilarity.
