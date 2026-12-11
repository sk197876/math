(** Giusti (2003), Proposition 10.1 and Theorem 10.3. Translating
    an interior patch retains the Lebesgue measure of the patch
    and the quadratic moments of the translated fields. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerProductUP
  EuclideanLebesgueDimensions EuclideanLebesgueTranslation
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurePushforward
  PushforwardMeasurableSets PushforwardMeasurabilityTransfer MeasurableGraphEquivalence
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP.
From Giusti2003 Require Import BoundaryScalarMeasurePullback.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTranslationPatch.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable z : X.
Local Notation tau := (fun x : E => (z+x : E)).
Variable P : set E.
Local Notation U := (tau @` P).
Local Notation mu := (measure_restrict Leb P).
Local Notation nu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb P).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).

Lemma giusti_10_1_translation_patch_pushforward :
  measure_pushforward tau mu = nu.
Proof.
apply: funext=> S; rewrite /measure_pushforward /measure_restrict.
rewrite -(@euclidean_lebesgue_translation R m z (P `&` (tau @^-1` S))).
congr (Leb _).
apply/seteqP; split.
- by move=> y [x [hx hS] <-]; split; first by exists x.
by move=> y [[x hx <-] hS]; exists x.
Qed.

Lemma giusti_10_1_translation_patch_measurable :
  measure_measurable Leb P -> measure_measurable Leb U.
Proof.
move=> hP.
have hPre : tau @^-1` U = P.
  apply/seteqP; split=> x.
  - by move=> [y hy e]; have e0 := addrI z e; rewrite -e0.
  by move=> hx; exists x.
have h0 := @pushforward_measurable_from_preimage R E E Leb tau U ltac:(by rewrite hPre).
by move: h0; rewrite (@euclidean_lebesgue_translation_pushforward R m z).
Qed.

Theorem giusti_10_1_translation_patch_integral (f : E -> R) b :
  I nu f b -> I mu (fun x => f (tau x)) b.
Proof.
exact: (@giusti_8_5_scalar_measure_pullback_integral R E E tau mu nu hm
  (addrI z) giusti_10_1_translation_patch_pushforward f b%:E).
Qed.

Theorem giusti_10_1_translation_patch_square_field
    (Y : lmodType R) (dot : Y -> Y -> R) (hY : is_inner_product dot)
    (u : E -> Y) b :
  is_measure_measurable_function nu (partial_function_total (u : E -> inner_metric_space hY)) ->
  I nu (fun x => (inner_norm hY (u x))^+2) b ->
  is_measure_measurable_function mu (partial_function_total
    (fun x : E => (u (tau x) : inner_metric_space hY))) /\
  I mu (fun x => (inner_norm hY (u (tau x)))^+2) b.
Proof.
move=> hu hb.
have h0 : is_measure_measurable_function (measure_pushforward tau mu)
    (partial_function_total (u : E -> inner_metric_space hY))
  by rewrite giusti_10_1_translation_patch_pushforward.
have hh := @measurable_function_pushforward_precompose R E E (inner_metric_space hY)
  tau mu (partial_function_total u) (addrI z) h0.
split; last exact: giusti_10_1_translation_patch_integral hb.
apply: (@measurable_function_graph_equivalent R E (inner_metric_space hY) mu _ _ _ hh)=> x y.
exact: iff_refl.
Qed.
End BoundaryTranslationPatch.
