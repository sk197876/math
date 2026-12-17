(** Federer (1969), 4.3.10, p. 447: the reciprocal ball averages
    in the second target integral can be written as sections of
    a product set. Reflection and translation identify its two
    Lebesgue sections. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNormedTopology EuclideanLebesgueDimensions EuclideanLebesgueHaar
  EuclideanReflectionTranslation TopologicalProductMaps TopologicalBorel BorelFamilyBasic
  ContinuousBorelPreimages MeasureUP MeasureBasic MeasureFiniteClosure
  BorelRegularMeasureUP MeasurePushforward ProductMeasure ProductSections
  ProductSetFubini ProductBorelRegularity CountablyMeasurableUP
  CountablyMeasurableSubsets CountablyMeasurableProduct
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension ExtendedRealOrderTopology
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureSubsetIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceHolderConvolution.
Variable R : realType.
Variable n : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variable mu : set E -> \bar R.
Hypothesis hMu : is_measure mu.
Hypothesis hReg : is_borel_regular_measure mu.
Hypothesis hCount : measure_countably_measurable mu setT.
Local Notation prod := (product_measure hLeb hMu).
Local Notation hp := (product_measure_is_measure hLeb hMu).
Local Notation P A B := ([set p : E*E | A p.1 /\ B (p.2-p.1)]).
Local Notation G B := (partial_function_total (fun y : E => mu [set z : E | B (z-y)])).

(** Source for [slice_holder_convolution_fubini]: apply 2.6.2(3),
    pp. 115–117, to the product relation used in the proof of
    Federer 4.3.10, p. 447. A Borel set in the countably
    measurable product has the required countable exhaustion. *)
Local Lemma slice_holder_convolution_fubini (A B : set E) :
  borel_set A -> borel_set B ->
  is_measure_subset_integral Leb A (G B) (prod (P A B)) /\
  is_measure_integral mu (partial_function_total (fun x =>
    Leb (product_horizontal_section (P A B) x))) (prod (P A B)).
Proof.
move=> hA hB.
have [D hD] := @euclidean_countable_open_base R n.
have hProdReg := @product_measure_borel_regular R E E Leb mu hLeb hMu
  D D hD hD (euclidean_lebesgue_borel_regular R n) hReg.
have hDiff : continuous (fun p : E*E => (p.2-p.1 : E)).
  move=> p; exact: (@continuousB R E [the topologicalType of (E*E)%type]
    snd fst p (@second_projection_continuous E E p) (@first_projection_continuous E E p)).
have hP : measure_measurable prod (P A B).
  apply: (borel_regular_borel_measurable hp hProdReg).
  change (borel_set ((@fst E E) @^-1` A `&` (fun p : E*E => p.2-p.1) @^-1` B)).
  apply: (borel_family_binary_intersection (borel_sets_family [the topologicalType of (E*E)%type])).
  - exact: (@continuous_borel_preimage [the topologicalType of (E*E)%type] E
      (@fst E E) (@first_projection_continuous E E) A hA).
  - exact: (@continuous_borel_preimage [the topologicalType of (E*E)%type] E
      (fun p : E*E => (p.2-p.1 : E)) hDiff B hB).
have hPC : measure_countably_measurable prod (P A B).
  apply: (measurable_subset_countably_measurable hp hP (fun _ _ => Logic.I)).
  exact: product_whole_countably_measurable (euclidean_lebesgue_countably_measurable R n) hCount.
have hI := (product_set_fubini hPC).2.2.
split; last exact: hI.2.
rewrite /is_measure_subset_integral.
apply: (measure_integral_graph_equivalent _ hI.1)=> y t.
case: (pselect (A y))=> hy.
- have he : product_vertical_section (P A B) y = [set z : E | B (z-y)].
    apply/seteqP; split=> z; first by move=> [_ hz].
    by move=> hz; split.
  rewrite (@partial_function_zero_extension_on _ _ 0%E A (G B) y t hy).
  change (mu (product_vertical_section (P A B) y) = t <-> mu [set z : E | B (z-y)] = t).
  by rewrite he.
- have he : product_vertical_section (P A B) y = set0.
    apply/seteqP; split=> z; first by move=> [hz _]; exact: hy hz.
    by move=> [].
  rewrite (@partial_function_zero_extension_off _ _ 0%E A (G B) y t hy).
  change (mu (product_vertical_section (P A B) y) = t <-> t = 0%E).
  by rewrite he (measure_empty hMu); split=> ->.
Qed.

(** Source for [slice_holder_convolution_exchange]: the interchange
    of the two translated-ball integrals in Federer 4.3.10, p. 447.
    Fubini and the Euclidean reflection-translation substitution of
    2.6.5 (pp. 119–120), as used in 4.1.2 (p. 347), give the
    equality for Borel sets A and B. *)
Lemma slice_holder_convolution_exchange (A B : set E) :
  borel_set A -> borel_set B ->
  exists J : \bar R,
    is_measure_subset_integral Leb A (G B) J /\ is_measure_subset_integral Leb B (G A) J.
Proof.
move=> hA hB.
have [hAB hI] := slice_holder_convolution_fubini hA hB.
have [hBA hJ] := slice_holder_convolution_fubini hB hA.
have hEq x : Leb (product_horizontal_section (P A B) x) =
    Leb (product_horizontal_section (P B A) x).
  have he : (fun y : E => x-y) @^-1` (product_horizontal_section (P B A) x) =
      product_horizontal_section (P A B) x.
    apply/seteqP; split=> y.
    - change (B (x-y) /\ A (x-(x-y)) -> A y /\ B (x-y)).
      by rewrite opprB addrCA subrr addr0; move=> [].
    - change (A y /\ B (x-y) -> B (x-y) /\ A (x-(x-y))).
      by rewrite opprB addrCA subrr addr0; move=> [].
  have he' := congr1 (fun m => m (product_horizontal_section (P B A) x))
    (@euclidean_reflection_translation_measure R n x).
  by rewrite /measure_pushforward he in he'.
have hJ' : is_measure_integral mu
    (partial_function_total (fun x => Leb (product_horizontal_section (P A B) x))) (prod (P B A)).
  apply: (measure_integral_graph_equivalent _ hJ)=> x a.
  change (Leb (product_horizontal_section (P B A) x) = a <->
    Leb (product_horizontal_section (P A B) x) = a).
  by rewrite hEq.
have hBoth := measure_integral_unique hI hJ'.
exists (prod (P A B)); split=> //.
by rewrite hBoth.
Qed.
End SliceHolderConvolution.
