(** Menne (2012), proof of 5.7(7), p. 31.
    Restrict a bounded Borel portion of the cylinder
    to a Borel carrier, apply coarea there, and use
    that the projection maps ambient null sets to
    base null sets in dimension m. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  HilbertFormCompactness NormMetric Hom EuclideanProjectionMetric EuclideanProjectionSpace
  OrthogonalInjectionSpaces AdjointUP HausdorffMeasure RectifiableSetUP MeasureRectifiableSubset
  TopologicalBorel BorelFamilyBasic MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureDensity MeasureDensityUP MeasureDensityNullSets RealFiniteDensityIntegral SummableRealFunctionUP
  NonnegativeDensitySetUpperBound RadonBorelRegularity BorelRegularMeasureUP
  MeasureNullModification PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  MeasureSubsetIntegral MeasureIntegralAlmostEquality MetricDensities LipschitzUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardRectifiableSeries AllardTangentMeasurability.
From Menne2012 Require Import NaturalFibreMultiplicity FibreDensityMeasurability
  DefectProjectionJacobian DefectFibreNullReplacement DefectIntegralCoarea.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectAmbientCoarea.
Variables (R : realType) (m n : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm P)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation HX := (@hausdorff_measure R X m).
Local Notation HY := (@hausdorff_measure R Y m).
Variable p : orthogonal_projection_metric_space R n m.
Local Notation pmap := (euclidean_projection_linear p).
Local Notation L := (hom_of_linear pmap).
Local Notation J := (menne_defect_bundle_jacobian L).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Local Notation nu := (menne_defect_jacobian_measure L V).
Local Notation density := (@menne_natural_density_value R XN mu m).

Theorem menne_defect_ambient_coarea (C : set X) (g : X -> nat) :
  is_varifold V -> @is_locally_rectifiable_set R n m C ->
  (forall x, ~ C x -> g x = 0%N) ->
  mu = measure_with_density HX (real_total_integrand (fun x => ((g x)%:R : R))) ->
  measure_almost_everywhere HX [set x |
    partial_function_graph (@metric_density R XN m mu) x ((g x)%:R : R)%:E] ->
  (forall (D : set X) (W : set Y),
    borel_set D -> D `<=` C -> is_measure_m_rectifiable HX m D ->
    is_measure_m_rectifiable HY m W -> measure_measurable HY W ->
    (forall x, D x -> W (pmap x)) ->
    is_measure_subset_integral HY W
      (partial_function_total (@menne_natural_fibre_sum R X Y pmap D g)) (nu D)) ->
  forall (A K : set X) (W : set Y),
    borel_set A -> A `<=` K -> compact K ->
    is_measure_m_rectifiable HY m W -> measure_measurable HY W ->
    (forall x, A x -> W (pmap x)) ->
    is_measure_subset_integral HY W
      (partial_function_total (@menne_natural_fibre_sum R X Y pmap A density)) (nu A).
Proof.
move=> is_V rectifiable_C support_g weight density_graph coarea A K W borel_A
  subset_K compact_K rectifiable_W meas_W projected_W.
have measure_X := @hausdorff_measure_is_measure R X m.
have measure_Y := @hausdorff_measure_is_measure R Y m.
have measure_V := varifold_measure is_V.
have radon_V := varifold_radon is_V.
have [D [B [borel_D borel_B inside_D inside_B null_BD]]] :=
  locally_rectifiable_borel_sandwich rectifiable_C.
have null_CD : HX (C `\` D) = 0%E.
  apply: (measure_null_subset measure_X _ null_BD).
  by move=> x [hx hn]; split=> //; exact: inside_B hx.
pose E := A `&` D.
have borel_E : borel_set E :=
  @borel_family_binary_intersection _ setT _ (borel_sets_family X) A D borel_A borel_D.
have subset_E_C : E `<=` C by move=> x [_ hx]; exact: inside_D hx.
have rectifiable_E : is_measure_m_rectifiable HX m E.
  apply: (measure_rectifiable_subset _ (rectifiable_C.2 K compact_K)).
  by move=> x [hxA hxD]; split; [exact: inside_D hxD | exact: subset_K hxA].
have nu_upper S : (nu S <= mu S)%E.
  pose rho := measure_with_density V (real_total_integrand J).
  change (is_true ((rho (pi @^-1` S) <= V (pi @^-1` S))%E)).
  have regular_V := radon_borel_regular measure_V radon_V.
  have projection_L : is_orthogonal_projection (@euclidean_inner_product R n)
    (@euclidean_inner_product R m) (hom_as_linear L) := orthogonal_projection_map_projection p.
  have bound := @nonnegative_density_set_upper_bound R GB V rho measure_V
    (fun z => (J z)%:E) (pi @^-1` S) 1
    (borel_regular_is_regular measure_V regular_V)
    (real_finite_density_total_laws (measure_with_density_laws V _)) ltr01.
  rewrite mul1e in bound.
  apply: bound=> z _; rewrite lee_fin.
  exact: (andP (@menne_defect_bundle_jacobian_bounds R m n L projection_L z)).2.
have [measure_mu _] := allard_3_1 is_V.
have [measure_nu _] := @menne_defect_jacobian_measure_radon R m n L
  (orthogonal_projection_map_projection p) V is_V.
have weight_law : is_measure_density HX (real_total_integrand
    (fun x => ((g x)%:R : R))) mu.
  by rewrite weight; exact: measure_with_density_laws.
have zero_on_Cc : mu (~` C) = 0%E.
  have z := finite_real_density_zero_locus_null measure_X weight_law.
  apply: (measure_null_subset measure_mu _ z).
  move=> x hx; change (((g x)%:R : R) = 0).
  by rewrite (support_g x hx).
have zero_on_CD : mu (C `\` D) = 0%E.
  exact: (measure_density_null_set measure_X weight_law null_CD).
have null_D : mu (~` D) = 0%E.
  apply: (measure_null_subset measure_mu _ (measure_null_union measure_mu zero_on_Cc zero_on_CD)).
  move=> x hx; case: (pselect (C x))=> h; [right | left]=> //; by split.
have nu_null_D : nu (~` D) = 0%E.
  have ub := nu_upper (~` D).
  by apply/eqP; rewrite eq_le (measure_nonnegative measure_nu) andbT -null_D.
have eq_nu : nu E = nu A.
  apply: (@measure_null_modification_value R X nu measure_nu E A (~` D) nu_null_D).
  move=> x hn; split; first by case.
  move=> hx; split=> //.
  by apply: contrapT=> outside; exact: hn outside.
have integral := coarea E W borel_E subset_E_C rectifiable_E rectifiable_W meas_W
  (fun x hx => projected_W x hx.1).
rewrite eq_nu in integral.
have null_graph : HX (~` [set x |
    partial_function_graph (@metric_density R XN m mu) x ((g x)%:R : R)%:E]) = 0%E := density_graph.
have null_projections := measure_null_union measure_X null_CD null_graph.
have lip : is_metric_lipschitz_bound setT (pmap : X -> Y) 1.
  by split; first exact: ler01; move=> x y _ _; rewrite mul1r; exact: euclidean_projection_nonexpanding.
have agree := @menne_natural_fibre_null_replacement R X Y m pmap E A g density
  ((C `\` D) `|` (~` [set x |
    partial_function_graph (@metric_density R XN m mu) x ((g x)%:R : R)%:E])) lip null_projections.
have agree_weights x : ~ ((C `\` D) `|` (~` [set x |
    partial_function_graph (@metric_density R XN m mu) x ((g x)%:R : R)%:E])) x ->
    (if x \in E then g x else 0%N) = (if x \in A then density x else 0%N).
  move=> outside.
  have graph : partial_function_graph (@metric_density R XN m mu) x ((g x)%:R : R)%:E.
    by apply: contrapT=> hn; apply: outside; right.
  rewrite (@menne_natural_density_valueE R XN mu m x (g x) graph).
  case: (pselect (E x))=> hxE; first by rewrite (mem_set hxE) (mem_set hxE.1).
  have no_E : x \notin E by apply/negP=> /set_mem.
  rewrite (negbTE no_E).
  case: (pselect (A x))=> hxA; last first.
  - have no_A : x \notin A by apply/negP=> /set_mem.
    by rewrite (negbTE no_A).
  rewrite (mem_set hxA).
  symmetry; apply: support_g=> hxC; apply: outside; left; split=> //.
  by move=> hxD; apply: hxE; split.
apply: (@measure_integral_almost_equal R Y HY measure_Y _ _ _ integral).
apply: (measure_almost_everywhere_mono measure_Y _ (agree agree_weights))=> y same.
case: (pselect (W y))=> hy.
- exists (@menne_natural_fibre_sum R X Y pmap E g y).
  split; apply/(partial_function_zero_extension_on _ _ _ hy); first by [].
  change (@menne_natural_fibre_sum R X Y pmap A density y =
    @menne_natural_fibre_sum R X Y pmap E g y).
  exact: esym same.
- exists 0%E.
  by split; apply/(partial_function_zero_extension_off _ _ _ hy).
Qed.

Theorem menne_defect_integral_ambient_coarea :
  (m <= n)%N -> is_integral_varifold V ->
  forall (A K : set X) (W : set Y),
    borel_set A -> A `<=` K -> compact K ->
    is_measure_m_rectifiable HY m W -> measure_measurable HY W ->
    (forall x, A x -> W (pmap x)) ->
    is_measure_subset_integral HY W
      (partial_function_total (@menne_natural_fibre_sum R X Y pmap A density)) (nu A).
Proof.
move=> dimension integral_V.
have [C [g [rectifiable_C _ support_g [weight density_graph] coarea]]] :=
  @menne_defect_integral_weighted_coarea_carrier R m n p V dimension integral_V.
exact: (@menne_defect_ambient_coarea C g integral_V.1 rectifiable_C support_g weight density_graph coarea).
Qed.

End DefectAmbientCoarea.
