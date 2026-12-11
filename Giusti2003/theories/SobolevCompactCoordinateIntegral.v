(** Giusti (2003), Lemma 3.3, p. 91. For the compactly supported
    factors used in Theorem 3.7, integrate the last variable to
    obtain a continuous compactly supported function of the remaining
    variables. Use the existing Euclidean product and signed integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct TopologicalProductMaps EuclideanCoordinateSplit
  EuclideanHeadFunctionFubini EuclideanLebesgueDimensions EuclideanLebesgueHaar InnerMetric
  LebesgueScalarMeasure BorelRegularMeasureUP MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence ParameterizedIntegral ParameterizedIntegralLaws
  ProductFunctionFubini PartialFunctionUP PartialFunctionBasic
  SummableRealFunctionUP PartialFunctionPrecomposition PartialProductSections
  CompactSupportFunctionUP CompactSupportFunctionLattice CompactSupportSummability CompactProductSections
  CompactSectionFunctional RealIntegralFunctionalUP RealIntegralFunctional RealIntegralFunctionalSealed MonotoneDaniellIntegralUP
  DaniellSpacePushforward DaniellIntegralNegation ProperMapUP.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevCompactCoordinateIntegral.
Variables (R : realType) (n : nat).
Local Notation E n := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb n := (@euclidean_lebesgue_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (@lebesgue_scalar_is_measure R).
Local Notation K T := (@compactly_supported_continuous_functions R T).
Local Notation X := (E n).
Local Notation Y := (E n.+1).
Local Notation P := [the topologicalType of (R^o * X)%type].
Local Notation Q := [the topologicalType of (X * R^o)%type].
Local Notation I mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation join := (@euclidean_join R n).
Local Notation cut := (@euclidean_split R n).

Local Lemma giusti_3_3_scalar_test_summable : K R^o `<=` summable_real_functions L1.
Proof.
apply: (@compactly_supported_summable R R^o L1 hL1).
- exact: (@borel_regular_borel_measurable R R^o L1 hL1 (@lebesgue_scalar_borel_regular R)).
exact: (@lebesgue_scalar_compact_finite R).
Qed.
Local Notation A := (@RealIntegralFunctional.value R R^o L1 (K R^o) giusti_3_3_scalar_test_summable).

Theorem giusti_3_3_compact_head_integral (f : Y -> R) : K Y f ->
  exists g : X -> R, K X g /\
    (forall x, I L1 (fun t => f (join (x,t))) (g x)) /\
    forall a, I (Leb n.+1) f a -> I (Leb n) g a.
Proof.
move=> hF.
pose J (p : P) := join (p.2,p.1).
pose Jinv (y : Y) : P := ((cut y).2,(cut y).1).
have eJ : cancel J Jinv by move=> [t z]; rewrite /J /Jinv euclidean_joinK.
have eI : cancel Jinv J.
  move=> y; rewrite /J /Jinv.
  by case: (cut y) (euclidean_splitK y)=> z t he; exact: he.
have hJC : continuous J.
  move=> z; apply: (@continuous_comp P Q Y (fun p => (p.2,p.1)) join z).
  - apply: topological_pair_continuous; [exact: second_projection_continuous | exact: first_projection_continuous].
  exact: euclidean_join_continuous.
have hIC : continuous Jinv.
  move=> y; apply: (@continuous_comp Y Q P cut (fun p => (p.2,p.1)) y).
  - exact: euclidean_split_continuous.
  apply: topological_pair_continuous; [exact: second_projection_continuous | exact: first_projection_continuous].
have hJP : is_proper_map J.
  move=> C hC.
  have e : J @^-1` C = Jinv @` C.
    apply/seteqP; split=> x.
    - move=> hx; exists (J x); first exact hx.
      exact: eJ.
    move=> [y hy <-]; change (C (J (Jinv y))); by rewrite eI.
  rewrite e; exact: continuous_compact (continuous_subspaceT hIC) hC.
pose F (p : P) := f (J p).
have hFK : K P F := @compactly_supported_compose R P Y J hJC hJP f hF.
have hA : is_real_integral_functional L1 (K R^o) A := RealIntegralFunctional.laws giusti_3_3_scalar_test_summable.
have hD := @real_integral_functional_is_monotone_daniell R R^o L1 hL1 (K R^o) A
  (@compactly_supported_continuous_functions_lattice R R^o) hA.
have gK := @compact_section_functional_compact_support R R^o X A F
    (@Rhausdorff R) (@locally_compactR R) (@metric_hausdorff R X) (monotone_daniell_is_daniell hD) hFK.
pose g x := A (fun t => f (join (x,t))).
have hG x : I L1 (fun t => f (join (x,t))) (g x).
  exact: (hA _ (@compact_product_first_section R R^o X F x (@Rhausdorff R) hFK)).
exists g; split; first exact gK.
split; first exact hG.
move=> a hI.
have h := @euclidean_head_function_fubini R n (real_total_integrand f) a%:E hI.
apply: (@measure_integral_graph_equivalent R X (Leb n) _ _ _ _ h)=> x z.
rewrite real_total_integrand_graph.
pose V := partial_product_vertical_section (partial_function_precompose join (real_total_integrand f)) x.
have hV : is_measure_integral L1 V (g x)%:E.
  exact: (measure_integral_graph_equivalent (fun t y => iff_refl _) (hG x)).
rewrite (parameterized_integral_specification L1 _ x z).
split; first by move=> hz; exact: esym (measure_integral_unique hz hV).
by move=> <-.
Qed.
End SobolevCompactCoordinateIntegral.
