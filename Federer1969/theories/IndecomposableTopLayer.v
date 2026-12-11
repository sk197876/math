(** Federer (1969), 4.2.25(g), p. 423. The first positive unit
    layer of an integer-valued top-current density is the original
    characteristic current of its first superlevel set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm AlternatingPairing
  CurrentSpaces CurrentPointEvaluation CurrentEvaluation
  OpenEuclideanCharacteristicCurrent NormalTopCoefficient
  EuclideanLebesgueDimensions MeasureUP MeasurableFunctionUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  PartialFunctionUP SummableRealFunctionUP
  CharacteristicFunctionUP CharacteristicFunctionSealed
  RealSubsetCharacteristicIntegral VitaliNonmeasurableSet
  SubgraphCurrentStatement SubgraphCurrentDetermined
  SubgraphHeightSliceGeometry SubgraphHeightLevelPushforward.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IndecomposableTopLayer.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation D := (@current_test_space R h2 n setT hV n).
Local Notation cv := (@current_value R h2 n setT hV n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).

Variable f : Z -> R.
Hypothesis hf : is_measure_measurable_function Leb (real_total_integrand f).
Local Notation E s := (@subgraph_height_superlevel R n f s).
Local Notation hE s := (@subgraph_height_superlevel_measurable R n f s hf).
Local Notation chi s := (@CharacteristicFunction.value R Z (E s)).
Local Notation hChi s := (@CharacteristicFunction.laws R Z (E s)).
Local Notation L s := (@subgraph_height_level_current R h2 n f hf s).

(** Source for [indecomposable_top_layer]: the first positive
    characteristic layer in the application of 4.5.9(13), p. 483,
    to Federer 4.2.25(g), p. 423. *)
Definition indecomposable_top_layer : C := L 1.

(** Source for [indecomposable_top_level_action]: the characteristic
    layer in Federer 4.2.25(g), p. 423, acts by multiplying the base
    top form's coefficient by the original superlevel indicator. *)
Lemma indecomposable_top_level_action (s : R) :
  @subgraph_current_restriction R h2 n (L s) (chi s).
Proof.
move=> phi.
have hAct := @open_euclidean_characteristic_current_action R h2 n
  setT hV (E s) (hE s) phi.
change (is_measure_subset_integral Leb (E s)
  (real_total_integrand (fun x => pairing (@normal_top_unit_vector R n)
    (@current_test_value R h2 n setT hV n phi x))) (cv (L s) phi)%:E)
  in hAct.
have e : (fun x : Z => pairing (@normal_top_unit_vector R n)
    (@current_test_value R h2 n setT hV n phi x)) = coef phi.
  apply: funext=> x; exact: esym (subgraph_current_coefficient_pairing phi x).
rewrite e in hAct.
have hI := (@real_subset_characteristic_integral R Z Leb (E s) (chi s)
  (coef phi) _ (hChi s)).1 hAct.
have eProduct : (fun x => chi s x * coef phi x) =
    (fun x => coef phi x * chi s x).
  by apply: funext=> x; rewrite mulrC.
by rewrite eProduct in hI.
Qed.

Hypothesis hInteger :
  measure_almost_everywhere Leb [set x | @real_integers R (f x)].

(** Source for [indecomposable_top_layer_level]: for every height
    strictly between zero and one the positive layer agrees with
    the first unit layer, supporting Federer 4.2.25(g), p. 423.
    Null changes in the density are erased by the current action. *)
Lemma indecomposable_top_layer_level (s : R) :
  0 < s -> s < 1 -> L s = indecomposable_top_layer.
Proof.
move=> hs hs1.
have hLe x : @real_integers R (f x) -> E s x -> E 1 x.
  move=> [z ez] hx.
  change (is_true (s <= f x)) in hx.
  change (is_true (1 <= f x)).
  rewrite leNgt; apply/negP=> hlt.
  have hpos : 0 < (z%:~R : R) by rewrite -ez; exact: lt_le_trans hs hx.
  have hbelow : (z%:~R : R) < 1 by rewrite -ez.
  have h := @real_integers_not_between R 0%Z z.
  rewrite add0r rmorph0 rmorph1 in h.
  exact: (h hpos hbelow).
have hBack x : E 1 x -> E s x.
  move=> hx; exact: le_trans (ltW hs1) hx.
have hSame : measure_almost_everywhere Leb [set x | chi s x = chi 1 x].
  apply: (measure_almost_everywhere_mono hLeb _ hInteger)=> x hx.
  change (chi s x = chi 1 x).
  case: (pselect (E s x))=> hxs.
  - by rewrite (characteristic_on_set (hChi s) hxs)
      (characteristic_on_set (hChi 1) (hLe x hx hxs)).
  - have hNo : ~ E 1 x by move=> h; exact: hxs (hBack x h).
    by rewrite (characteristic_off_set (hChi s) hxs)
      (characteristic_off_set (hChi 1) hNo).
apply: (@current_values_extensional R h2 n n setT hV)=> phi.
have hS := indecomposable_top_level_action s phi.
have hOne := indecomposable_top_level_action 1 phi.
have hAlmost : measure_almost_equal Leb
    (real_total_integrand (fun x => coef phi x * chi s x))
    (real_total_integrand (fun x => coef phi x * chi 1 x)).
  apply: (measure_almost_everywhere_mono hLeb _ hSame)=> x hx.
  exists (coef phi x * chi s x)%:E; split.
  - exact/real_total_integrand_graph.
  - apply/real_total_integrand_graph.
    by change (chi s x = chi 1 x) in hx; rewrite hx.
exact: EFin_inj (measure_integral_unique
  (measure_integral_almost_equal hLeb hS hAlmost) hOne).
Qed.
End IndecomposableTopLayer.
