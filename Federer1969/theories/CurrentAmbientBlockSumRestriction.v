(** Federer (1969), 4.2.29, p. 435. The local sum of
    blocks, viewed in the original ambient current space,
    is the measurable restriction to the common patch. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  CurrentSpaces CurrentDomain CurrentIntegrationCriterion
  CurrentRepresentableLinear
  CurrentSupportGeometry CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws
  CurrentDisjointCarrierVariation CurrentOpenCarriedRestriction
  CurrentScaledVariationAndOrientation CurrentMeasurableRestriction
  CurrentSlicesUP
  NormalisedCurrentSealed TopologicalBorel ContinuousBorelPreimages
  IsotropyGroupTopology
  MeasureUP MeasureBasic MeasureAlmostBasic MeasureScaleIntegral
  MeasurePushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentAmbientBlockSumRestriction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hB)).
Variables W V : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Hypothesis hV : @open XT V.
Local Notation WT := (current_domain R n W).
Local Notation C := (@current_space R h2 n W hW p).
Local Notation spt := (@current_support R h2 n W hW p).
Local Notation Rep := (@is_integration_representable_current R h2 n p W hW).
Local Notation mu Q hQ := (@NormalisedCurrent.measure R h2 n p W hW Q hQ).
Local Notation var Q hQ := (@CurrentOpenAmbientVariation.value R h2 n p W hW
  Q hQ).
Local Notation A := [set x : WT | V (set_val x)].

(** Source for [current_open_subset_measurable]: the common
    open patch of Federer 4.2.29, p. 435 is measurable for
    the original variation on the current-domain type. *)
Lemma current_open_subset_measurable (T : C) (hT : Rep T) :
  measure_measurable (mu T hT) A.
Proof.
apply: (@current_slice_borel_set_measurable R h2 n W hW p T hT).
change (@borel_set WT ((@set_val XT W) @^-1` V)).
exact: (@continuous_borel_preimage WT XT (@set_val XT W)
  (@set_type_val_continuous XT W) V (@open_borel_set XT V hV)).
Qed.

(** Source for [current_ambient_block_sum_restriction]:
    the literal current equality of Federer 4.2.29, p. 435
    in the original ambient W, without a change of domain. *)
Theorem current_ambient_block_sum_restriction (I : finType)
    (T : C) (hT : Rep T) (P : I -> C) (hP : forall i, Rep (P i))
    (c : I -> R) (B : I -> set X) :
  (forall i, B i `<=` V /\ var (P i) (hP i) (~` B i) = 0%E) ->
  spt (T - \sum_i c i *: P i) `<=` W `\` V ->
  @current_measurable_restriction R h2 n p W hW T hT A
    (@current_open_subset_measurable T hT) = \sum_i c i *: P i.
Proof.
move=> hB hEq.
pose Q i := c i *: P i.
have hQ i : Rep (Q i).
  have h := @represented_current_linear R h2 n p W hW
    (c i) (P i) 0 (hP i) (@represented_current_zero R h2 n p W hW).
  by rewrite addr0 in h.
have hS : Rep (\sum_i Q i).
  apply: big_ind.
  - exact: represented_current_zero.
  - move=> C1 C2 hC1 hC2.
    have h := @represented_current_linear R h2 n p W hW 1 C1 C2 hC1 hC2.
    by rewrite scale1r in h.
  by move=> i _; exact: hQ i.
have hTerm i D : var (Q i) (hQ i) D = (`|c i|%:E * var (P i) (hP i) D)%E.
  have hEq' := @current_scaled_variation R h2 n p W hW (P i) (hP i) (c i) (hQ
  i).
  by rewrite (@current_open_ambient_variation_actual R h2 n p W hW (Q i) (hQ i))
    (@current_open_ambient_variation_actual R h2 n p W hW (P i) (hP i))
    hEq' /measure_scale /measure_pushforward.
have hCarried i : var (Q i) (hQ i) (~` B i) = 0%E.
  by rewrite hTerm (hB i).2 mule0.
apply: (@current_open_carried_restriction R h2 n p W V hW hV T (\sum_i Q i)
  hT hS (@current_open_subset_measurable T hT) hEq).
have hm := @current_open_ambient_variation_measure R h2 n p W hW (\sum_i Q i)
  hS.
apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
apply: le_trans (@current_ambient_variation_sequence_subadditive R h2 n p W hW
  I Q hQ (index_enum I) hS (~` V)) _.
rewrite big1 // => i _.
apply: (@measure_null_subset R XT _
  (@current_open_ambient_variation_measure R h2 n p W hW (Q i) (hQ i))
  (~` V) (~` B i) _ (hCarried i)).
by move=> x hx hb; exact: hx ((hB i).1 x hb).
Qed.
End CurrentAmbientBlockSumRestriction.
