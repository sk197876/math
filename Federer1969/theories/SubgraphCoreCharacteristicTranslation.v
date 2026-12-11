(** Federer (1969), 4.5.9, p. 487. The variation of a difference
    of characteristic top currents is Lebesgue measure restricted
    to the symmetric difference, in the full-domain presentation
    used by the translation estimate. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm NormOpenDomainLaws EuclideanLebesgueDimensions
  EuclideanCharacteristicCurrent CurrentSpaces
  CurrentAmbientVariation CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  MeasureUP MeasureRestriction
  NormalTopSlabForm SubgraphCurrentBoundary
  SubgraphCharacteristicDifferenceVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_core_characteristic_difference]: reuse
    the variation of characteristic differences from p. 488 in
    the whole-domain presentation used by translations on p. 487. *)
Theorem subgraph_core_characteristic_difference (R : realType)
    (h2 : (1 + 1 : R) != 0) m :
  let n := m.+1 in
  let X := R_n R n in
  let L := @euclidean_lebesgue_measure R n in
  let Char := @euclidean_characteristic_current R h2 n in
  let hFull := fun (x : X) (_ : True) => @norm_full_domain_interior R X
    (inner_norm (@euclidean_inner_productP R n)) x in
  forall (A B : set X) (hA : measure_measurable L A)
      (hB : measure_measurable L B),
  exists hT : @is_integration_representable_current R h2 n n setT hFull
      (Char A hA - Char B hB),
    @current_ambient_variation R h2 n n (Char A hA - Char B hB) hT =
      measure_restrict L ((A `\` B) `|` (B `\` A)).
Proof.
rewrite -addn1 => n X L Char hFull A B hA hB.
pose V := (@normal_top_whole_interior R m).
pose claim h := exists hb : @is_integration_representable_current R h2 n n
    setT h (@subgraph_current_characteristic_cast R h2 m h
      (Prop_irrelevance hFull h) A hA -
      @subgraph_current_characteristic_cast R h2 m h
        (Prop_irrelevance hFull h) B hB),
  @CurrentOpenAmbientVariation.value R h2 n n setT h _ hb =
    measure_restrict L ((A `\` B) `|` (B `\` A)).
have hV : claim V := @subgraph_characteristic_difference_variation R h2 m
  A B hA hB.
have e : V = hFull := Prop_irrelevance _ _.
have h : claim hFull by rewrite -e.
rewrite /claim /subgraph_current_characteristic_cast in h.
rewrite (Prop_irrelevance (Prop_irrelevance hFull hFull) (erefl hFull)) in h.
have [hRep hEq] := h.
exists hRep.
by move: hEq; rewrite current_open_ambient_variation_actual.
Qed.
