(** Federer (1969), 4.5.9, p. 488. The variation of the difference
    of the two subgraph currents is Lebesgue measure restricted to
    their symmetric difference. The restriction is evaluated on each
    original target set, including the inverse images used in Fubini. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers AlternatingPairing
  CurrentSpaces CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureDensity
  MeasureIntegralUP MeasurableFunctionUP MeasureStepCharacteristic
  MeasureStepIntegralIdentification SummableRealFunctionUP
  BorelRegularMeasureUP CharacteristicFunctionUP CharacteristicFunctionSealed
  RegularCharacteristicDensity RealSubsetCharacteristicIntegral
  NormalTopSlabForm NormalTopCoefficient SubgraphCurrentHead
  SubgraphCurrentStatement SubgraphCurrentRegionBorel
  SubgraphCurrentDetermined SubgraphCurrentBoundary
  SubgraphMeasurableTopVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphCharacteristicDifferenceVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation m := (n + 1)%N.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hV := (@normal_top_base_interior R m).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation rep h := (@is_integration_representable_current R h2 m m setT h).
Local Notation rho h T hT :=
  (@CurrentOpenAmbientVariation.value R h2 m m setT h T hT).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation top := (e_lambda (@coordinate_basis R m) (ord_tuple m)).
Local Notation ch A := (@CharacteristicFunction.value R X A).
Local Notation region := (@subgraph_current_region R n).
Local Notation diff A B := ((A `\` B) `|` (B `\` A)).
Local Notation chi h A hA := (@subgraph_current_characteristic_cast R h2 n _
  (Prop_irrelevance hFull h) A hA).

(** Source for [subgraph_characteristic_top_restriction]: the original
    characteristic current of 4.1.8, p. 362, is a top current weighted
    by the characteristic function of its set, as used in Federer
    4.5.9, p. 488. The proof of openness does not change the test action. *)
Local Lemma subgraph_characteristic_top_restriction (A : set X)
    (hA : measure_measurable Leb A) :
  @subgraph_current_restriction R h2 m (chi hV A hA) (ch A).
Proof.
move=> phi.
have hAct := @subgraph_current_characteristic_cast_action R h2 n hV
  (Prop_irrelevance hFull hV) A hA phi.
have hI := (@real_subset_characteristic_integral R X Leb A (ch A)
  (fun x => pairing top (@current_test_value R h2 m setT hV m phi x)) _
  (@CharacteristicFunction.laws R X A)).1 hAct.
have e : (fun x : X => ch A x * pairing top
    (@current_test_value R h2 m setT hV m phi x)) =
    (fun x : X => @normal_top_coefficient R h2 m phi x * ch A x).
  by apply: funext => x; rewrite subgraph_current_coefficient_pairing mulrC.
by rewrite e in hI.
Qed.

(** Source for [subgraph_characteristic_difference_absolute]: the
    pointwise identity behind the first measure equality in Federer
    4.5.9, p. 488. The characteristic values differ by one in absolute
    value precisely on the symmetric difference. *)
Local Lemma subgraph_characteristic_difference_absolute (A B : set X) :
  is_characteristic_function (diff A B) (fun x => `|ch A x - ch B x|).
Proof.
have hA := @CharacteristicFunction.laws R X A.
have hB := @CharacteristicFunction.laws R X B.
split=> x /=.
  move=> [[hxA hnB]|[hxB hnA]].
    by rewrite (characteristic_on_set hA hxA)
      (characteristic_off_set hB hnB) subr0 normr1.
  by rewrite (characteristic_on_set hB hxB)
    (characteristic_off_set hA hnA) sub0r normrN normr1.
move=> hx.
have [hxA|hnA] := pselect (A x); have [hxB|hnB] := pselect (B x).
- by rewrite (characteristic_on_set hA hxA)
    (characteristic_on_set hB hxB) subrr normr0.
- exfalso; exact: hx (or_introl (conj hxA hnB)).
- exfalso; exact: hx (or_intror (conj hxB hnA)).
- by rewrite (characteristic_off_set hA hnA)
    (characteristic_off_set hB hnB) subrr normr0.
Qed.

(** Source for [subgraph_characteristic_difference_variation]: the
    original total variation of two characteristic currents subtracted
    is Lebesgue measure restricted to the symmetric difference, as
    used for G_e and G in Federer 4.5.9, p. 488. This form retains
    the arbitrary measurable carriers and the original ambient measure. *)
Lemma subgraph_characteristic_difference_variation (A B : set X)
    (hA : measure_measurable Leb A) (hB : measure_measurable Leb B) :
  exists hT : rep hU (chi hU A hA - chi hU B hB),
    rho hU (chi hU A hA - chi hU B hB) hT = measure_restrict Leb (diff A B).
Proof.
have hMeas Q (hQ : measure_measurable Leb Q) :
    is_measure_measurable_function Leb (real_total_integrand (ch Q)).
  exact: (@measurable_partial_real_embedding R X Leb hm _
    (@measurable_total_characteristic_function R X Leb hm Q (ch Q)
      (@CharacteristicFunction.laws R X Q) hQ)).
have [hT eT] := @subgraph_top_difference_variation R h2 m
  (ch A) (ch B) (chi hV A hA) (chi hV B hB) (hMeas _ hA) (hMeas _ hB)
  (subgraph_characteristic_top_restriction hA)
  (subgraph_characteristic_top_restriction hB).
have hReg := @borel_regular_is_regular R
  (inner_metric_space (@euclidean_inner_productP R m)) Leb hm
  (euclidean_lebesgue_borel_regular R m).
have eD := @regular_characteristic_measure_with_density R X Leb hm hReg
  (diff A B) _ (subgraph_characteristic_difference_absolute A B).
pose claim h := exists hb : rep h (chi h A hA - chi h B hB),
  rho h (chi h A hA - chi h B hB) hb = measure_restrict Leb (diff A B).
have hV' : claim hV by exists hT; rewrite eT eD.
have eV : hV = hU by exact: Prop_irrelevance.
by rewrite eV in hV'.
Qed.

(** Source for [subgraph_region_difference_variation]: the first
    equality of the regularisation step in Federer 4.5.9, p. 488.
    The two subgraph regions can come from any real-valued height
    functions. Restricting the resulting measure to the base tube
    p inverse(K) gives the volume in the printed equality. *)
Lemma subgraph_region_difference_variation (f k : R_n R n -> R) :
  let C := @subgraph_current_region_current R h2 n f -
    @subgraph_current_region_current R h2 n k in
  exists hC : rep hU C,
    rho hU C hC = measure_restrict Leb (diff (region f) (region k)).
Proof.
exact: (@subgraph_characteristic_difference_variation (region f) (region k)
  (subgraph_current_region_measurable f).1
  (subgraph_current_region_measurable k).1).
Qed.

End SubgraphCharacteristicDifferenceVariation.
