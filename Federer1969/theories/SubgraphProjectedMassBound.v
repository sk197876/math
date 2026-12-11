(** Federer (1969), 4.5.9, p. 486. For a locally Lipschitzian f, the
    projected variation of S is bounded by Lebesgue measure plus the
    variation of the base boundary. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates HilbertFormCompactness ExteriorGrading FiniteExteriorPowers
  ExteriorMaps ExteriorIndices ExteriorMapScaling ExteriorNorm GradedComponents
  ExteriorHomogeneousProducts ExteriorNormNaturality ExteriorCovectorInner
  ExteriorFrameUnitNorm
  AssociatedSubspace DualityMaps DualityBoundary UpperDualityNorm
  AlternatingForms AlternatingPairing OneFormIdentification OneCovectorInterior
  ComassEuclidean CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  CurrentOneFormWedgeBound SliceRectifiableZetaSimple
  SingleCoordinateProjection TwoCoordinateSelections CurrentSpaces
  CurrentBoundary CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  LipschitzUP EuclideanLebesgueDimensions MeasureUP MeasureBasic
  RegularMeasureUP
  BorelRegularMeasureUP MeasurePushforward MeasureDensity MeasureDensityBounds
  MeasureUpperIntegralMonotone MeasureUpperIntegralSubadditive
  MeasureIntegralBounds MeasureBoundGraphEquivalence
  MeasureFiniteRealSumIntegral MeasureSubsetIntegral
  MeasureDensityUP MeasureAlmostUP RealTotalCharacteristicBounds
  RealFiniteDensityIntegral RealSubsetIntegralGraph SummableRealFunctionUP
  PartialZeroExtension PartialFunctionExtensionality PartialExtendedArithmetic
  ExtendedRealOrderTopology ExtendedRealPartial
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopCoefficient
  SubgraphCurrentStatement SubgraphCurrentBoundary SubgraphGraphOrientation
  SubgraphJacobianLinear SubgraphMassDerivative SubgraphVerticalContraction
  SubgraphBaseBoundaryVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphProjectedMassBound.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation BZ := (@euclidean_inner_productP R n).
Local Notation NZ := (inner_norm BZ).
Local Notation hNZ := (inner_norm_real_norm BZ).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation IZ := (inner_metric_space BZ).
Local Notation c := (@coordinate_basis R n).
Local Notation hc := (@coordinate_basisP R n).
Local Notation top := (e_lambda c (ord_tuple n)).
Local Notation p := (@normal_top_projection R n).
Local Notation last := (@normal_top_last_covector R n).
Local Notation MX := (@current_vector_mass R h2 (n + 1) n).
Local Notation MZ := (@current_vector_mass R h2 n d).

(** Source for [subgraph_one_covector_norm_square]: the sum of squares
    of the coordinate derivatives on p. 486 in Federer 4.5.9 equals the
    squared Euclidean norm of the degree-one covector. Supporting lemma
    by the orthonormal exterior coordinates of 1.7.5, p. 33. *)
Local Lemma subgraph_one_covector_norm_square (L : Hom Z R^o) :
  (exterior_covector_norm h2 BZ hc (one_form L)) ^+ 2 =
  \sum_i (L (c i) : R) ^+ 2.
Proof.
rewrite (@covector_orthonormal_parseval R h2 Z (@euclidean_inner_product R n)
  BZ n c hc 1 c hc (@subgraph_coordinate_orthonormal R n)).
pose idx (l : Lambda n 1) := tnth (val l) ord0.
rewrite (reindex_onto (@single_coordinate_selection n) idx); last first.
  by move=> l _; exact/esym/singleton_selection_from_coordinate.
transitivity (\sum_(i : 'I_n)
    (pairing (e_lambda c (val (single_coordinate_selection i))) (one_form L))
      ^+ 2).
  apply: eq_bigl => i.
  by rewrite /idx /single_coordinate_selection /= tnth0 eqxx.
apply: eq_bigr => i _.
change ((pairing (e_lambda c [tuple i]) (one_form L) : R) ^+ 2 =
  (L (c i) : R) ^+ 2).
have -> : e_lambda c [tuple i] = e_lambda idfun [tuple c i].
  apply: val_inj.
  change (component_val (e_lambda c [tuple i]) =
    component_val (e_lambda idfun [tuple c i])).
  by rewrite !e_lambdaE.
by rewrite pairing_tuple one_formE.
Qed.

(** Source for [subgraph_projected_contraction_mass_square]: the
    mass of the projected contraction is the norm of the derivative
    in the calculation on pp. 486–487 in Federer 4.5.9. Contracting a
    unit top vector preserves the covector norm by 1.7.8, p. 34, and
    the contracted vector is simple by 1.6.3, p. 24. Supporting lemma. *)
Lemma subgraph_projected_contraction_mass_square (L : Hom Z R^o) :
  (MZ (positive_one_covector_interior h2 top (one_form L))) ^+ 2 =
  \sum_i (L (c i) : R) ^+ 2.
Proof.
pose raw := D_upper h2 top (ltn0Sn d) (one_form L).
have e : positive_one_covector_interior h2 top (one_form L) =
    exterior_reindex (subn1 n) raw by [].
have hSimple : (0 < d)%N -> simple (exterior_reindex (subn1 n) raw).
  move=> hd; apply: slice_rectifiable_reindex_simple.
  apply: (@D_upper_preserves_simple R h2 Z n c hc top 1 (ltn0Sn d)).
    by rewrite ltnS.
  exact: current_one_covector_simple.
rewrite e (@current_simple_vector_euclidean_norm R h2 n d _ hSimple)
  exterior_norm_reindex.
have hTop : exterior_norm h2 BZ top = 1.
  exact: euclidean_top_product_unit_norm.
rewrite /raw (@upper_duality_norm R h2 Z (@euclidean_inner_product R n)
  BZ n c hc top hTop 1 (ltn0Sn d)).
exact: subgraph_one_covector_norm_square.
Qed.

Variable f : Z -> R.
Local Notation rho x := (positive_one_covector_interior h2
  (subgraph_graph_orientation f x) last).
Local Notation delta x := (exterior_power_map (hom_as_linear p) d (rho x)).
Local Notation a x := (MX (subgraph_graph_orientation f x)).
Local Notation b x := (MZ (delta x)).

(** Source for [subgraph_graph_projected_density_bound]: the pointwise
    inequality (1 + |Df|^2)^(1/2) <= 1 + |Df| in the proof of Federer
    4.5.9 (1), p. 486. Both current densities use the zero convention
    off the differentiability domain. Supporting lemma. *)
Lemma subgraph_graph_projected_density_bound x : a x <= 1 + b x.
Proof.
have hb : 0 <= b x := real_seminorm_nonnegative
  (@current_vector_mass_real_norm R h2 n d).1 _.
have [hDx|hDx] := pselect (exists L : Hom Z R^o,
    has_norm_differential NZ NA setT f x L); last first.
  have -> : a x = 0.
    by rewrite (subgraph_graph_orientation_undefined hDx)
      (real_seminorm_zero (@current_vector_mass_real_norm R h2 (n + 1) n).1).
  exact: addr_ge0 ler01 hb.
have [L hL] := hDx.
have eB : (b x) ^+ 2 = \sum_i (L (c i) : R) ^+ 2.
  rewrite (@subgraph_vertical_projection_value R h2 d f x L hL).
  exact: subgraph_projected_contraction_mass_square.
rewrite (subgraph_graph_orientation_mass h2 hL) -eB.
have hPos : 0 <= 1 + (b x) ^+ 2 by rewrite addr_ge0 ?sqr_ge0 ?ler01.
rewrite -(ler_sqr (sqrtr_ge0 _) (addr_ge0 ler01 hb)) sqr_sqrtr //.
by nra.
Qed.

(** Source for [subgraph_density_add_one_bound]: applying the
    inequality on p. 486 of Federer 4.5.9 (1) to arbitrary sets uses
    monotonicity and subadditivity of the upper integral, 2.4.3,
    pp. 81–82, and the density formula of 2.4.10, p. 85. *)
Local Lemma subgraph_density_add_one_bound (mu : set Z -> \bar R)
    (hm : is_measure mu) (hr : is_regular_measure mu) (A : set Z) :
  (measure_with_density mu (real_total_integrand (fun x => a x)) A <=
    mu A + measure_with_density mu (real_total_integrand (fun x => b x)) A)%E.
Proof.
pose cut (w : Z -> R) x := if pselect (A x) then w x else 0.
have eCut w : partial_function_zero_extension (0%E : extended_real_line R)
    A (real_total_integrand w) = real_total_integrand (cut w).
  apply: partial_function_graph_extensionality.
  apply: real_subset_total_graph => x hx; by rewrite /cut; case: pselect.
pose u := cut (fun x => a x).
pose v := cut (fun x : Z => 1).
pose w := cut (fun x => b x).
have hPoint x : u x <= v x + w x.
  rewrite /u /v /w /cut; case: (pselect (A x)) => hx.
    exact: subgraph_graph_projected_density_bound.
  by rewrite addr0.
have hOrd := @real_total_pointwise_order_almost R Z mu hm u
  (fun x => v x + w x) hPoint.
have hMon := @measure_upper_integral_monotone R Z mu hm _ _ hOrd.
have eOne := @regular_measure_unit_density_value R Z mu
  (measure_with_density mu (real_total_integrand (fun _ => 1))) hm hr
  (measure_with_density_laws mu _) A.
rewrite (measure_with_density_laws mu) /measure_subset_upper_integral
  eCut in eOne.
have hV : (0 <= measure_upper_integral mu (real_total_integrand v))%E.
  rewrite eOne; exact: (@measure_nonnegative R Z mu hm A).
have hB x : 0 <= b x := real_seminorm_nonnegative
  (@current_vector_mass_real_norm R h2 n d).1 _.
have hW := @measure_density_nonnegative R Z mu _ hm _
  (measure_with_density_laws mu (real_total_integrand (fun x => b x)))
  (@real_total_nonnegative_almost R Z mu hm (fun x => b x) hB) A.
rewrite (measure_with_density_laws mu) /measure_subset_upper_integral
  eCut in hW.
rewrite !(measure_with_density_laws mu) /measure_subset_upper_integral
  !eCut -eOne.
apply: (le_trans hMon).
rewrite -(@measure_upper_integral_graph_equivalent R Z mu _ _
  (real_total_sum_embedding_graph v w)).
pose s := (measure_upper_integral mu (real_total_integrand v) +
  measure_upper_integral mu (real_total_integrand w))%E.
case: (ltP s (+oo)%E) => hs; last exact: le_trans (leey _) hs.
apply: (measure_upper_integral_subadditive hm _ hs).
by rewrite /extended_add (ge0_adde_def hV hW).
Qed.

Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation repS :=
  (@is_integration_representable_current R h2 (n + 1) n setT hU S).
Local Notation repB := (@is_integration_representable_current R h2 n d setT hV).
Local Notation varS hS :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) n setT hU S hS).
Local Notation varB T hB :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV (bd T) hB).
Local Notation Leb := (@euclidean_lebesgue_measure R n).

(** Source for [subgraph_graph_projected_variation_bound]: the
    inequality p_#||S|| <= L^n + ||dT|| at the end of the proof of
    Federer 4.5.9 (1), p. 486. All target sets are allowed. *)
Theorem subgraph_graph_projected_variation_bound (T : C) (hS : repS)
    (hB : repB (bd T)) :
  @subgraph_current_restriction R h2 n T f -> forall A : set EZ,
  (measure_pushforward p (varS hS) A <= Leb A + varB T hB A)%E.
Proof.
move=> hT A.
rewrite (subgraph_graph_projected_variation hLip hS)
  (subgraph_graph_jacobian_density h2 hLip)
  (@subgraph_lipschitz_boundary_ambient_variation R h2 d f hLip T hB hT).
have hm := euclidean_lebesgue_is_measure R n.
exact: (@subgraph_density_add_one_bound Leb hm
  (@borel_regular_is_regular R IZ Leb hm
    (@euclidean_lebesgue_borel_regular R n)) A).
Qed.

End SubgraphProjectedMassBound.
