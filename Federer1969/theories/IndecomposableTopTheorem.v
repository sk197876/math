(** Federer (1969), 4.2.25(g), p. 423. An indecomposable integral
    top current has one signed characteristic layer, by the two
    boundary integrals in 4.5.9(13). The sign accounts for both
    orientations of the fixed Euclidean current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentSpaces CurrentBoundary CurrentMassSealed NormalCurrentsUP
  IntegralCurrentClassesUP RectifiableCurrentBasic SmoothCompactSet
  NormalTopCoefficient EuclideanLebesgueDimensions MeasureUP
  MeasureAlmostUP MeasureAlmostBasic VitaliNonmeasurableSet TopologicalGroupUP
  OpenEuclideanCharacteristicCurrent SubgraphCurrentStatement
  SubgraphHeightSliceGeometry SubgraphHeightLevelPushforward
  IndecomposableCurrentStatement IndecomposableTopSign IndecomposableZeroTop
  IndecomposableTopIntegerDensity IndecomposableTopLayer
  IndecomposableTopLayerIntegral IndecomposableTopLayerMass
  IndecomposableTopBoundaryMass IndecomposableTopNegateDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IndecomposableTopPositive.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation H := (forall x : X, setT x -> norm_domain_interior NX setT x).
Local Notation CAt hU m := (@current_space R h2 n setT hU m).
Local Notation C m := (CAt hV m).
Local Notation iAt hU := (@is_integral_current R h2 n setT hU n).
Local Notation NAt hU := (@current_normal_mass R h2 n setT hU n).
Local Notation M m := (@CurrentMass.value R h2 n m setT hV).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation hyp f T := (@subgraph_current_hypotheses R h2 n T f).
Local Notation meas hHyp := (let: And3 hf _ _ := hHyp in hf).
Local Notation layer f hHyp := (@indecomposable_top_layer R h2 n f (meas hHyp)).
Local Notation level f hHyp s :=
  (@subgraph_height_level_current R h2 n f (meas hHyp) s).
Local Notation carrier f := (@subgraph_height_superlevel R n f 1).
Local Notation layer_set_meas f hHyp :=
  (@subgraph_height_superlevel_measurable R n f 1 (meas hHyp)).
Local Notation int_density f :=
  (measure_almost_everywhere Leb [set x | @real_integers R (f x)]).
Local Notation iParts hU T := (@indecomposable_full_domain R h2 n n hU T).

(** Source for [indecomposable_top_layer_normal_split]: the first
    positive layer in Federer 4.2.25(g), p. 423, is integral and
    splits the full normal mass, by 4.5.9(13) and 4.2.16(2). *)
Local Lemma indecomposable_top_layer_normal_split
    (f : X -> R) (T : C n) (hHyp : hyp f T)
    (K : smooth_compact_set hNX setT) :
  iAt hV T -> int_density f ->
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  let Q := layer f hHyp in
  iAt hV Q /\ NAt hV T = (NAt hV Q + NAt hV (T - Q))%E.
Proof.
move=> hInt hInteger hOff Q.
have [J [_ hJ]] := hInt.
have hFin := @rectifiable_current_finite_mass R h2 n d setT hV J (bd T) hJ.
have hLevel s : 0 < s -> s < 1 -> level f hHyp s = Q.
  exact: (@indecomposable_top_layer_level R h2 n f (meas hHyp) hInteger s).
have [hFinQ eB] := @indecomposable_top_boundary_mass_split R h2 d f T Q
  hHyp hFin hLevel.
split.
  exact: (@indecomposable_top_layer_integral R h2 d f (meas hHyp) K hOff hFinQ).
have [_ hAction _] := hHyp.
have eM := @indecomposable_top_layer_mass_split R h2 n f (meas hHyp)
  T hAction.
change ((M n T + M d (bd T))%E =
  (M n Q + M d (bd Q) + (M n (T - Q)%R + M d (bd (T - Q)%R)))%E).
by rewrite eM eB addeACA.
Qed.

(** Source for [indecomposable_positive_top_characteristic]: the
    positive-dimensional part of Federer 4.2.25(g), p. 423. Use a
    positive unit layer of T or of -T if available. If both layers
    are zero, the integer density and the current vanish. *)
Local Theorem indecomposable_positive_top_characteristic (hU : H)
    (T : CAt hU n) : iParts hU T ->
  exists (a : R) (A : set X) (hA : measure_measurable Leb A),
    (a = 1 \/ a = -1) /\ T = a *:
      @open_euclidean_characteristic_current R h2 n setT hU A hA.
Proof.
move: T; rewrite (Prop_irrelevance hU hV) => T hInd.
have [f [K [hHyp hInteger hOff hMass]]] :=
  @indecomposable_top_integer_density R h2 d T hInd.1.
pose Q := layer f hHyp.
case: (pselect (Q = 0)) => hQ.
  pose g : X -> R := fun x => - f x.
  have hHypNeg : hyp g (- T) := indecomposable_top_negated_density hHyp.
  pose Qneg := layer g hHypNeg.
  case: (pselect (Qneg = 0)) => hQneg.
    have hPosNull := @indecomposable_top_layer_zero_null R h2 n f
      (meas hHyp) hQ.
    have hNegNull := @indecomposable_top_layer_zero_null R h2 n g
      (meas hHypNeg) hQneg.
    have eT := @indecomposable_top_two_null_layers R h2 d f T
      hInteger hMass hPosNull hNegNull.
    exists 1, (carrier f), (layer_set_meas f hHyp); split; first by left.
    change (T = 1 *: Q).
    by rewrite eT hQ scale1r.
  have hIndNeg := @indecomposable_full_domain_opposite R h2 n n hV T hInd.
  have hIntegerNeg : int_density g.
    apply: (measure_almost_everywhere_mono hm _ hInteger) => x hx.
    exact: (TopologicalGroupUP.subgroup_inv (@real_integers_subgroup R) hx).
  have hOffNeg x : ~ smooth_compact_carrier K x -> g x = 0.
    by move=> hx; rewrite /g hOff // oppr0.
  have [hIntQn eN] := @indecomposable_top_layer_normal_split
    g (- T) hHypNeg K hIndNeg.1 hIntegerNeg hOffNeg.
  have eNeg := @indecomposable_full_domain_part_eq R h2 n n hV
    (- T) Qneg hIndNeg hIntQn hQneg eN.
  exists (-1), (carrier g), (layer_set_meas g hHypNeg); split;
    first by right.
  change (T = (-1) *: Qneg).
  by rewrite -eNeg scaleN1r opprK.
have [hIntQ eN] := @indecomposable_top_layer_normal_split
  f T hHyp K hInd.1 hInteger hOff.
have eT := @indecomposable_full_domain_part_eq R h2 n n hV
  T Q hInd hIntQ hQ eN.
exists 1, (carrier f), (layer_set_meas f hHyp); split; first by left.
change (T = 1 *: Q).
by rewrite scale1r.
Qed.

End IndecomposableTopPositive.

(** Source for [federer_4_2_25_g]: the top-dimensional assertion of
    Federer 4.2.25(g), p. 423. With E^n fixed, an indecomposable
    integral top current is a characteristic current with either
    orientation. The result includes dimension zero. *)
Theorem federer_4_2_25_g (R : realType) (h2 : (1 + 1 : R) != 0) n :
  let X := R_n R n in
  let hFull := fun (x : X) (_ : True) => norm_full_domain_interior
    (inner_norm (@euclidean_inner_productP R n)) x in
  forall T : @current_space R h2 n setT hFull n,
    @is_indecomposable_current R h2 n n T ->
    exists (a : R) (A : set X)
           (hA : measure_measurable (@euclidean_lebesgue_measure R n) A),
      (a = 1 \/ a = -1) /\ T = a *:
        @open_euclidean_characteristic_current R h2 n setT hFull A hA.
Proof.
case: n => [|d] /= T hInd.
  exact: (@federer_4_2_25_g_zero R h2 T hInd).
exact: (@indecomposable_positive_top_characteristic R h2 d _ T hInd).
Qed.
