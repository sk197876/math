(** Federer (1969), 4.3.5, p. 442: Fubini expresses a rectangular
    test integral as a ball mean in the first factor of integrals
    over the second factor. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLebesgueDimensions EuclideanBlockCoordinates
  EuclideanBlockLinearMaps EuclideanBlockIntegral MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureConullZeroIntegral MeasureSubsetIntegral
  MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  MeasureSummableFiniteValues PartialFunctionUP PartialFunctionBasic
  PartialFunctionPrecomposition PartialZeroExtension ExtendedRealOrderTopology
  PartialFunctionExtensionUP PartialFunctionExtensionSealed
  ProductMeasure ProductSummableFubini PartialProductSections
  ParameterizedIntegral ParameterizedIntegralLaws SummableRealFunctionUP
  TotalScalarCutoff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIteratedHorizontalFubini.
Variable R : realType.
Variables n v : nat.
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R v)).
Local Notation W := (inner_metric_space (@euclidean_inner_productP R (n + v))).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation nu := (@euclidean_lebesgue_measure R v).
Local Notation xi := (@euclidean_lebesgue_measure R (n + v)).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation hn := (euclidean_lebesgue_is_measure R v).
Local Notation prod := (product_measure hm hn).
Local Notation hp := (product_measure_is_measure hm hn).
Local Notation join := (@euclidean_block_join R n v).
Local Notation p := (@euclidean_first_block R n v).

(** Source for [slice_iterated_horizontal_fubini]: the Fubini
    step for N_{rho,sigma} on p. 442 of Federer 4.3.5, with an
    arbitrary measurable first-factor restriction. A summable
    representative of the inner integral is selected on the
    whole first factor. The section identity retains its
    almost-everywhere quantifier and its actual values. *)
Lemma slice_iterated_horizontal_fubini (u : W -> R) :
  is_measure_summable xi (real_total_integrand u) ->
  exists v0 : Y -> R,
    is_measure_summable mu (real_total_integrand v0) /\
    measure_almost_everywhere mu [set y | is_measure_integral nu
      (real_total_integrand (fun z => u (join (y, z)))) (v0 y)%:E] /\
    forall (A : set Y) a, is_measure_subset_integral xi (p @^-1` A)
      (real_total_integrand u) a%:E ->
      is_measure_subset_integral mu A (real_total_integrand v0) a%:E.
Proof.
move=> [b hb].
pose F := real_total_integrand (fun yz : Y * Z => u (join yz)).
have hF := euclidean_block_integral_transfer hb.
have hFp : is_measure_integral prod F b%:E.
  apply: (measure_integral_graph_equivalent _ hF)=> yz a.
  exact: iff_refl.
pose I := parameterized_integral nu (partial_product_vertical_section F).
have hI : is_measure_integral mu I b%:E := (product_summable_fubini hFp).1.
pose v0 y := fine (@PartialFunctionExtension.value Y (extended_real_line R) I 0 y).
have hExt := @PartialFunctionExtension.laws Y (extended_real_line R) I 0.
have hFin := @measure_summable_finite_almost R Y mu hm I (ex_intro _ b hI).
have hAgree : measure_almost_everywhere mu
    [set y | partial_function_graph I y (v0 y)%:E].
  apply: (measure_almost_everywhere_mono hm _ hFin)=> y [a [ha hA]].
  have hVal : (v0 y)%:E = a.
    change ((fine (@PartialFunctionExtension.value Y (extended_real_line R) I 0 y))%:E = a).
    by rewrite (hExt y a ha) fineK.
  by change (partial_function_graph I y (v0 y)%:E); rewrite hVal.
have hV : is_measure_integral mu (real_total_integrand v0) b%:E.
  apply: (measure_integral_almost_equal hm hI).
  apply: (measure_almost_everywhere_mono hm _ hAgree)=> y hy.
  by exists (v0 y)%:E; split; [exact: hy | apply/real_total_integrand_graph].
exists v0; split; first by exists b.
split.
  apply: (measure_almost_everywhere_mono hm _ hAgree)=> y hy.
  exact: (parameterized_integral_specification _ _ _ _).1 hy.
move=> A a hA.
pose D := A `*` (@setT Z).
pose FD := partial_function_zero_extension (0 : extended_real_line R) D F.
have hFD : is_measure_integral prod FD a%:E.
  have hI0 := euclidean_block_integral_transfer hA.
  apply: (measure_integral_graph_equivalent _ hI0)=> w c.
  case: w=> y z.
  change (partial_function_graph
      (partial_function_zero_extension (0 : extended_real_line R)
        (p @^-1` A) (real_total_integrand u)) (join (y, z)) c <->
    partial_function_graph FD (y, z) c).
  rewrite /FD !partial_function_zero_extension_graph.
  have hP : p (join (y, z)) = y.
    change (fst (euclidean_block_split (join (y, z))) = y).
    by rewrite euclidean_block_joinK.
  change ((A (p (join (y, z))) /\ partial_function_graph (real_total_integrand u) (join (y, z)) c) \/
    (~ A (p (join (y, z))) /\ c = 0) <->
    ((A y /\ True) /\ partial_function_graph F (y, z) c) \/
    (~ (A y /\ True) /\ c = 0)).
  rewrite hP.
  split.
    move=> [[hy hu] | [hy hz]].
      by left; split; first split.
    right; split=> //.
    by move=> [hY _]; exact: hy hY.
  move=> [[[hy _] hu] | [hy hz]].
    by left; split.
  right; split=> //.
  by move=> h; apply: hy; split.
have hFDout := (product_summable_fubini hFD).1.
apply: (measure_integral_almost_equal hm hFDout).
apply: (measure_almost_everywhere_mono hm _ hAgree)=> y hy.
case: (pselect (A y))=> hAy.
  exists (v0 y)%:E; split.
    have hIy := (parameterized_integral_specification _ _ _ _).1 hy.
    apply: (parameterized_integral_specification _ _ _ _).2.
    apply: (measure_integral_graph_equivalent _ hIy)=> z c.
    change (partial_function_graph F (y, z) c <-> partial_function_graph FD (y, z) c).
    have hDy : D (y, z) by split.
    by rewrite /FD (partial_function_zero_extension_on 0 F c hDy).
  by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
exists 0; split.
  apply: (parameterized_integral_specification _ _ _ _).2.
  apply: (measure_almost_zero_integral hn).
  apply: (measure_almost_everywhere_mono hn _ (measure_almost_everywhere_true hn)).
  move=> z _.
  have hDy : ~ D (y, z) by move=> [hY _]; exact: hAy hY.
  change (partial_function_graph FD (y, z) 0).
  by rewrite /FD (partial_function_zero_extension_off 0 F 0 hDy).
by rewrite partial_function_zero_extension_off.
Qed.

End SliceIteratedHorizontalFubini.
