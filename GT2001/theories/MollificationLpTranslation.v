(** Gilbarg and Trudinger (2001), Theorem 7.25, pp. 170–171, (7.55).
    Translation preserves the actual Lebesgue norm of the
    field used in the translated regularisations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  RealNormUP NormMetric LocalUniquenessExample VectorDaniellHypotheses
  EuclideanLebesgueDimensions EuclideanAdditiveGroup EuclideanLebesgueTranslation
  EuclideanLebesgueCompactInner RadonImageLpPullback
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  PartialFunctionExtensionality MeasureLpNorm MeasureExponentDomain
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LpTranslation.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation G := (@total_scalar_function R T).
Variable p : R.
Local Notation L := (total_scalar_lp Leb p%:E).
Local Notation N := (finite_total_scalar_lp_norm Leb p%:E).

Lemma gt_7_25_scalar_lp_translation (f : T -> R) (z : T) :
  L f -> L (fun x => f (z+x)) /\ N (fun x => f (z+x)) = N f.
Proof.
move=> hf.
pose tau := @euclidean_translation R n z.
have hTau : continuous tau := @euclidean_translation_continuous R n z.
have hMu := @euclidean_lebesgue_translation_pushforward R n z.
have hR := @euclidean_lebesgue_radon R n.
have hR' : RadonMeasureUP.is_radon_measure (MeasurePushforward.measure_pushforward tau Leb) by rewrite /tau hMu.
have hCount : CountablyMeasurableUP.measure_countably_measurable (MeasurePushforward.measure_pushforward tau Leb) setT.
  rewrite /tau hMu; exact: euclidean_lebesgue_countably_measurable.
have [D [hD hDense]] := @scalar_norm_separable R.
have hfP := (@total_scalar_lp_finite_equivalence R T Leb hm p f).1 hf.
have pull := @radon_image_lp_pullback R T T R^o NS GS Leb hm hR tau hTau hR' D hD hDense hCount p (G f).
rewrite /tau hMu in pull.
have [hPull hNorm] := pull hfP.
have e : partial_function_precompose tau (G f) = G (fun x => f (z+x)).
  apply: partial_function_graph_extensionality=> x y.
  by [].
rewrite -/tau e in hPull hNorm.
have hL := (@total_scalar_lp_finite_equivalence R T Leb hm p _).2 hPull.
split=> //.
by rewrite /finite_total_scalar_lp_norm /total_scalar_lp_norm /measure_exponent_norm hNorm.
Qed.
End LpTranslation.
