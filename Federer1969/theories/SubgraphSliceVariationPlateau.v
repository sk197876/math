(** Federer (1969), 4.5.9 (13), p. 489. The variation of a
    compactly cut-off current agrees with the original variation on
    each Borel subset of the plateau. This permits 4.3.2(2) to be
    applied to compact currents before exhausting the whole space. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentContraction CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalTopSlabForm NormalTopStatement
  NormalTopScalarVariation AlternatingZero SmoothTestSpaces
  MeasureUP MeasureSubsetIntegral MeasureSubsetConstantIntegral MeasureDensityUP
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence
  PartialFunctionBasic PartialZeroExtension ExtendedRealOrderTopology
  SummableRealFunctionUP TopologicalBorel MapSliceDensityMeasure
  SlicePropertiesFiniteVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphSliceVariationPlateau.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C := (@current_space R h2 (n + 1) setT hU m).
Local Notation D0 := (@current_test_space R h2 (n + 1) setT hU 0).
Local Notation rep := (@is_integration_representable_current R h2
  (n + 1) m setT hU).
Local Notation cv0 := (@current_test_value R h2 (n + 1) setT hU 0).
Local Notation var := (@normal_top_variation R h2 n m).
Local Notation cut beta := (@current_contraction R h2 (n + 1) 0 m setT hU
  (smooth_test_inclusion (@current_smooth_space_laws R h2 (n + 1)
    setT hU 0) beta)).

(** Source for [subgraph_slice_variation_plateau]: by the variation
    formula for a scalar contraction, 4.1.7, p. 358, the scalar
    cutoff used in Federer 4.5.9 (13), p. 489, preserves the mass on
    every Borel set on which its value is one. *)
Lemma subgraph_slice_variation_plateau (P : C) (hP : rep P) (beta : D0)
    (A : set UT) : borel_set A ->
  (forall x, A x -> zero_form_value (cv0 beta (set_val x)) = 1) ->
  var (cut beta P) A = var P A.
Proof.
move=> hA hPlateau.
have [hCut hD] := @normal_top_scalar_contraction_variation R h2 n m
  P hP beta.
rewrite (normal_top_variation_represented hCut)
  (normal_top_variation_represented hP) (hD A).
pose mu := @NormalisedCurrent.measure R h2 (n + 1) m setT hU P hP.
have hm := slice_variation_measure hP.
have hMeas := map_slice_variation_borel_measurable hP hA.
have hOne : (0 <= (1 : R)%:E)%E by rewrite lee_fin ler01.
have hI := @measure_nonnegative_constant_subset_integral R UT mu A 1%E
  hm hMeas hOne.
rewrite mul1e in hI.
pose abs_beta := fun x : UT => `|zero_form_value (cv0 beta (set_val x))|.
have hI' : is_measure_subset_integral mu A
    (real_total_integrand abs_beta) (mu A).
  apply: (measure_integral_graph_equivalent _ hI) => x a.
  rewrite !partial_function_zero_extension_graph real_total_integrand_graph.
  case: (pselect (A x)) => hx.
    by rewrite /abs_beta (hPlateau x hx) normr1.
  by split; case=> [[ha _] | hz]; [exfalso | right | exfalso | right].
symmetry.
exact: measure_upper_integral_unique hI'.2.1
  (measure_upper_integral_specification _ _).
Qed.

End SubgraphSliceVariationPlateau.
