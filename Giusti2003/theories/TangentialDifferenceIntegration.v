(** Giusti (2003), section 8.1, (8.5), p. 263, and Theorem 10.3,
    p. 352. A tangential translation preserves the Lebesgue measure
    restricted to the upper half-space. A change of variable gives
    the two signed difference-quotient integrals in (8.5). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  FiniteCoordinates EuclideanAdditiveGroup EuclideanLebesgueDimensions EuclideanLebesgueTranslation
  MeasureUP MeasureRestriction MeasurePushforward PushforwardMeasurabilityTransfer
  RadonWeightedPushforwardIntegral PartialFunctionUP MeasureIntegralUP ExtendedRealOrderTopology
  MeasurableFunctionUP MeasurableGraphEquivalence SummableRealFunctionUP SummableRealArithmetic MeasureIntegralGraphEquivalence.
From Giusti2003 Require Import TangentialDifferenceTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DifferenceIntegration.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n.+1)).
Local Notation normal := (@coordinate_head R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation U := [set x : E | 0 < normal x].
Local Notation mu := (measure_restrict Leb U).
Local Notation hMu := (measure_restrict_is_measure hLeb U).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variable e : E.
Hypothesis hE : normal e = 0.
Variable t : R.
Local Notation F := (@euclidean_translation R n.+1 (t*:e)).
Local Notation B := (@euclidean_translation R n.+1 (- (t*:e))).

Lemma giusti_8_5_tangential_half_space_measure : measure_pushforward F mu = mu.
Proof.
apply: funext=> S.
rewrite /measure_pushforward /measure_restrict.
have eU : F @^-1` U = U.
  have h x : normal (F x) = normal x.
    rewrite /euclidean_translation addrC.
    exact: (@giusti_8_4_tangential_translate R n e hE x t).
  apply/seteqP; split=> x.
  - change (0 < normal (F x) -> 0 < normal x); by rewrite h.
  change (0 < normal x -> 0 < normal (F x)); by rewrite h.
rewrite -{1}eU -preimage_setI.
exact: (congr1 (fun nu => nu (U `&` S)) (@euclidean_lebesgue_translation_pushforward R n.+1 (t*:e))).
Qed.

Lemma giusti_8_1_tangential_translate_integral (w : E -> R) b :
  Int w b -> Int (fun x => w (F x)) b.
Proof.
move=> hw.
have hinj : injective F := can_inj (@euclidean_translationK R n.+1 (t*:e)).
have hWM : is_measure_measurable_function (measure_pushforward F mu) (real_total_integrand w).
  by rewrite giusti_8_5_tangential_half_space_measure; exact: hw.1.
have hComp := @measurable_function_pushforward_precompose R E E (extended_real_line R)
  F mu (real_total_integrand w) hinj hWM.
have hPre : is_measure_measurable_function mu (real_total_integrand (fun x => w (F x))).
  apply: (@measurable_function_graph_equivalent R E (extended_real_line R) mu _ _ _ hComp)=> x z.
  change (partial_function_graph (real_total_integrand w) (F x) z <->
    partial_function_graph (real_total_integrand (fun y => w (F y))) x z).
  by rewrite !real_total_integrand_graph.
have h := @real_total_pushforward_integral_iff R E E mu hMu F w hPre b%:E.
rewrite giusti_8_5_tangential_half_space_measure in h.
exact: h.2 hw.
Qed.

Theorem giusti_8_1_tangential_integration_by_parts (f g : E -> R) (a b : R) :
  Int (fun x => f x * g x) a -> Int (fun x => f x * g (B x)) b ->
  Int (fun x => f x * (t^-1 * (g x-g (B x)))) (t^-1*(a-b)) /\
  Int (fun x => (t^-1 * (f (F x)-f x)) * g x) (t^-1*(b-a)).
Proof.
move=> hA hB.
pose w x := f x*g (B x).
have hVec : Int (fun x => f (F x)*g x) b.
  have hI := @giusti_8_1_tangential_translate_integral w b hB.
  have hW : (fun x => w (F x)) = fun x => f (F x)*g x.
    apply: funext=> x; by rewrite /w (@euclidean_translationK R n.+1 (t*:e)).
  by rewrite hW in hI.
split.
- have h := @real_total_integral_scale R E mu hMu _ _ t^-1
    (@real_total_integral_subtract R E mu hMu _ _ a b hA hB).
  have eL : (fun x => t^-1 * (f x*g x-f x*g (B x))) =
      (fun x => f x*(t^-1*(g x-g (B x)))).
    apply: funext=> x; ring.
  by rewrite eL in h.
have h := @real_total_integral_scale R E mu hMu _ _ t^-1
  (@real_total_integral_subtract R E mu hMu _ _ b a hVec hA).
have eR : (fun x => t^-1 * (f (F x)*g x-f x*g x)) =
    (fun x => (t^-1*(f (F x)-f x))*g x).
  apply: funext=> x; ring.
by rewrite eR in h.
Qed.
End DifferenceIntegration.
