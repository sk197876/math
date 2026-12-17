(** Federer (1969), 4.3.11, p. 449: the transverse chart action
    becomes the Hausdorff integral on the fibre. Use the actual
    signed integral transformation of 3.2.5, pp. 244–245, whose
    multiplicity is one on the image of the injective chart. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology finmap.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness NormDifferentialUP LipschitzUP
  EuclideanLebesgueDimensions EuclideanLinearJacobian EuclideanJacobianMeasurable
  Jacobian CountingMeasure MappingMultiplicity MeasureUP MeasureBasic HausdorffMeasure
  AreaTransformIntegrands AreaIntegralTransformation MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialZeroExtensionLaws
  PartialDensityProduct SummableRealFunctionUP RealMetricBackground ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope fset_scope.
Local Open Scope classical_set_scope.

Section ChartArea.
Variable R : realType.
Variables d N : nat.
Local Notation E a := (R_n R a).
Local Notation I a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation Leb := (@euclidean_lebesgue_measure R d).
Local Notation H := (@hausdorff_measure R (I N) d).
Local Notation hH := (@hausdorff_measure_is_measure R (I N) d).
Variable F : I d -> I N.
Variable A : set (I d).
Variable D : E d -> Hom (E d) (E N).
Hypotheses (hF : @is_metric_lipschitz R (I d) (I N) setT F)
  (hA : measure_measurable Leb A)
  (hInj : forall u v, A u -> A v -> F u=F v -> u=v)
  (hD : forall u, A u -> has_norm_differential (NX d) (NX N) setT F u (D u)).
Variable g : I N -> real_line_metric R.
Local Notation Jac u := (euclidean_linear_jacobian d (D u)).
Local Notation Jf := (@extended_euclidean_jacobian R d N F).
Local Notation Nf y := (@mapping_multiplicity R (I d) (I N) F A y).

(** Source for [slice_transverse_chart_area]: the fibre parametrization
    used in Federer 4.3.11, p. 449, with the original area integrals
    and Jacobian of 3.2.5, pp. 244–245. *)
Theorem slice_transverse_chart_area a :
  is_measure_subset_integral Leb A (real_total_integrand (fun u=>g (F u)*Jac u)) a <->
  is_measure_subset_integral H (F @` A) (real_total_integrand g) a.
Proof.
have hCount y : Nf y = (if pselect ((F @` A) y) then 1%E else 0%E).
  case: pselect=> [[u hu huY]|hy].
  - pose B : {fset [the choiceType of I d]} := [fset u].
    have hOne : mapping_fibre F A y = [set` B].
      apply/seteqP; split=> v.
      + move=> [hv hvY]; have -> := hInj hv hu (eq_trans hvY (esym huY)).
        change (is_true (u \in B)); exact: fset11.
      change ((v \in B) -> A v /\ F v=y).
      by move/fset1P=> ->.
    by rewrite /mapping_multiplicity hOne counting_measure_finite /B cardfs1.
  have hEmpty : mapping_fibre F A y=set0.
    apply/seteqP; split=> v; last by move=> [].
    move=> [hv hEq]; by apply: hy; exists v.
  by rewrite /mapping_multiplicity hEmpty (measure_empty (counting_measure_is_measure R (I d))).
have hAlt : @has_area_transform_alternative R d N F A g.
  right; left.
  apply: (measure_almost_everywhere_mono hH _ (measure_almost_everywhere_true hH))=> y _.
  change (is_true (Nf y< +oo)%E).
  move: (hCount y).
  by case: (pselect ((F @` A) y))=> hCase ->; [exact: ltry (1:R)|exact: ltry (0:R)].
have hJac u : A u -> partial_function_graph Jf u (Jac u)%:E.
  move=> hu; exists (Jac u); split; last by [].
  apply: (euclidean_jacobian_graph d setT F u (Jac u)).2.
  by exists (D u); split=> //; exact: hD.
have eS u t : partial_function_graph (@area_transform_source_integrand R d N F A g) u t <->
    partial_function_graph (partial_function_zero_extension (0 : extended_real_line R) A
      (real_total_integrand (fun v=>g (F v)*Jac v))) u t.
  rewrite /area_transform_source_integrand.
  case: (pselect (A u))=> hu.
  - rewrite !partial_function_zero_extension_on // real_total_integrand_graph.
    split.
    + move/partial_density_product_graph=> [s [w [hs [hw <-]]]].
      have eJ := partial_function_single_valued hw (hJac u hu).
      by change ((g (F u))%:E=s) in hs; rewrite -hs eJ EFinM.
    move=> <-; apply/partial_density_product_graph.
    by exists (g (F u))%:E,(Jac u)%:E; split=> //; split; [exact: hJac|rewrite EFinM].
  by rewrite !partial_function_zero_extension_off.
have eT y t : partial_function_graph (@area_transform_target_integrand R d N F A g) y t <->
    partial_function_graph (partial_function_zero_extension (0 : extended_real_line R) (F @` A)
      (real_total_integrand g)) y t.
  change (((g y)%:E*Nf y)%E=t <->
    partial_function_graph (partial_function_zero_extension (0 : extended_real_line R) (F @` A)
      (real_total_integrand g)) y t).
  rewrite hCount; case: pselect=> hy.
  - by rewrite mule1 partial_function_zero_extension_on // real_total_integrand_graph.
  by rewrite mule0 partial_function_zero_extension_off.
have h := @euclidean_area_integral_transformation R d N F A g hF hA hAlt a.
split=> hI.
- apply: (measure_integral_graph_equivalent eT); apply: h.1.
  exact: (measure_integral_graph_equivalent (fun u t=>iff_sym (eS u t)) hI).
apply: (measure_integral_graph_equivalent eS); apply: h.2.
exact: (measure_integral_graph_equivalent (fun y t=>iff_sym (eT y t)) hI).
Qed.
End ChartArea.
