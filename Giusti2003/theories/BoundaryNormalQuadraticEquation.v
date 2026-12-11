(** Giusti (2003), section 10.2, proof of (10.39).
    The normal quadratic has constant second derivatives.
    Integration by parts gives its signed volume load on the
    half-cube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerProductUP InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP Hom Bilinear
  NormDifferentialUP NormDifferentialLinear NormOpenDomainLaws NormRegularity NormRegularityOperations
  NormPartialDerivative NormFiniteLinearBound CurrentMapDifferential
  EllipticSystemForms EllipticTestExtension EllipticSymbolOperator EllipticSymbolProfile EllipticIntegrationByParts
  SymmetricForms MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness SummableRealFunctionUP LatticeL1ApproximationLaws RestrictedTotalLone MeasureSplit
  TotalScalarCutoff RealSubsetIntegralGraph.
From Giusti2003 Require Import BoundaryRoundPatchMeasure BoundaryNormalQuadratic BoundaryHalfCube
  BoundaryHalfCubeCutoff.
From Giusti2003 Require Import BoundaryNormalQuadraticTests BoundaryDirichletZeroExtension BoundaryTraceCompactErrors BoundaryMatchingTraceSubtraction.
From Federer Require Import NormClassOneUP NormRegularityBilinear NormHigherCurveDerivativeUP NormDifferentialChain NormDifferentialFiniteCalculus
  EuclideanRankOneInner EuclideanHomInnerCharts EuclideanCoordinateMetric FieldCoordinateFunctional
  MeasureSubsetIntegral SummableRealArithmetic.
From Giusti2003 Require Import BoundaryChartZeroTraceTest.

Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalQuadraticEquation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu := (measure_restrict Leb half).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation e := (@coordinate_basis R m).
Variable A : S_m H R^o 2.


Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation p := (@field_coordinate_functional R m ord0).
Local Notation L b := (rank (e ord0) b).
Local Notation YT := (inner_metric_space hY).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation quad := (@giusti_10_9_normal_quadratic R n k).
Local Notation grad := (@giusti_10_9_normal_gradient R n k).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Lemma giusti_10_39_normal_quadratic_regular (b : Y) :
  norm_class_all_orders GX GY setT (quad b).
Proof.
have hP : norm_bounded_linear NX NS p.
  exists 1; split; first exact: ler01.
  by move=> x; change (`|x ord0| <= 1*NX x); rewrite mul1r; exact: euclidean_coordinate_norm_bound.
have hOpen x (_ : setT x) := @norm_full_domain_interior R X NX x.
have hb i := @norm_class_constant R X Y NX NY GX GY setT ((2:R)^-1*:b) i hOpen.
have hp i := @norm_class_linear R X R^o NX NS GX GS setT p i hOpen hP.
have e0 : quad b = fun x => p x*:(p x*:((2:R)^-1*:b)).
  by apply: funext=> x; rewrite /giusti_10_9_normal_quadratic !scalerA expr2.
move=> i; rewrite e0.
exact: (norm_class_scalar_product (hp i) (norm_class_scalar_product (hp i) (hb i))).
Qed.

Theorem giusti_10_39_normal_quadratic_weak_load b g0 :
  elliptic_symbol_core A (fun i j => grad b (e i) (e j)) = -g0 ->
  forall r, 0 < r -> exists v : X -> Y,
    @giusti_10_32_flat_trace R n k v (D v) /\
    (forall x, Q r x -> v x=quad b x /\ D v x=grad b x) /\
    forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
      I (fun x => elliptic_form_value A (D v x) (D phi x)) s /\
      I (fun x => dot g0 (phi x)) s.
Proof.
move=> hLoad r hr.
have [v [vj [K [C0 [C1 [hv [hvj [hK [hQ [hOff [hB hLim]]]]]]]]]]] :=
  @giusti_10_39_normal_quadratic_tests R n k b r hr.
have hTrace := @giusti_10_39_trace_from_compact_errors R n k v vj K C0 C1 hv hvj hK hOff hB hLim.
exists v; split; first exact: hTrace.
split; first exact: hQ.
move=> phi hPhi.
have hFull := @elliptic_test_whole_extension R m k (Q r) phi hPhi.
have hReg := giusti_10_39_normal_quadratic_regular b.
have hOp : @is_elliptic_operator_value R m k A setT (quad b) (fun _ => -g0).
  apply: (@elliptic_operator_of_partials R m k A setT (quad b) _ (fun j x => grad b x (e j))
    (fun i j _ => grad b (e i) (e j)) (hReg 2%N)).
  - move=> i x _.
    exact: (@norm_differential_partial R m Y NX NY GX GY setT (quad b) x (grad b x)
      (@giusti_10_9_normal_quadratic_differential R n k b x) i).
  - move=> i j x _.
    have h := @giusti_10_9_normal_gradient_differential R n k b x.
    have hP := @hom_evaluation_bounded R m k (e j).
    have hD := @norm_differential_postcompose R X H Y NX _ NY GX setT (grad b) x (grad b)
      (@hom_evaluation R m k (e j)) h hP.
    exact: (@norm_differential_partial R m Y NX NY GX GY setT _ x _ hD i).
  by move=> x _; rewrite hLoad.
have [d [hd hVol]] := @federer_5_2_11_integration_by_parts R m k A (quad b) (hReg 2%N) phi hFull _ hOp.
have hQ0 : Q r `<=` half by rewrite -(@giusti_10_20_full_cube_half R n r hr)=> x hx; exact: hx.1.
have hPhi0 := @giusti_10_32_test_in_larger_domain R m k (Q r) half hQ0 (@giusti_8_5_flat_half_space_interior R n) phi hPhi.
have hMeas := @giusti_10_3_half_space_measurable R n.
have restrict (f : E -> R) e0 :
  (forall x, ~half x -> f x = 0) ->
  is_measure_subset_integral Leb setT (real_total_integrand f) e0%:E -> I f e0.
  move=> hF h0.
  have h := (@real_subset_integral_total R E Leb setT _ _ _ (fun _ _ => erefl)
    (fun _ hN => False_rect _ (hN Logic.I))).1 h0.
  apply: (@restricted_real_integral_cutoff_iff R E Leb hm half _ _ hMeas).2.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  rewrite !real_total_integrand_graph.
  case: (pselect (half x))=> hx; first by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off // hF.
have hOffD := (@elliptic_test_restricted_gradient R m k half phi hPhi0).2.
have hd0 : I (fun x => elliptic_form_value A (D (quad b) x) (D phi x)) d.
  apply: restrict hd=> x hx.
  by rewrite hOffD // (bil0r (elliptic_form_symmetric_bilinear A).1).
exists d; split.
- apply: (measure_integral_graph_equivalent _ hd0)=> x z.
  rewrite !real_total_integrand_graph.
  case: (pselect (Q r x))=> hx.
  + by rewrite (hQ x hx).2 (@current_map_differential_unique R m k setT (quad b) x (grad b x)
      (@giusti_10_9_normal_quadratic_differential R n k b x)).
  have hZ := (@elliptic_test_restricted_gradient R m k (Q r) phi hPhi).2 x hx.
  by rewrite hZ !(bil0r (elliptic_form_symmetric_bilinear A).1).
have eVol : I (fun x => dot (-g0) (phi x)) (-d).
  apply: (@restricted_real_integral_cutoff_iff R E Leb hm half _ _ hMeas).2.
  apply: (measure_integral_graph_equivalent _ hVol)=> x z.
  rewrite !real_total_integrand_graph.
  case: (pselect (half x))=> hx; first by rewrite total_scalar_cutoff_on.
  have [S [_ [hSH hOff0]]] := hPhi0.2.
  have h0 := hOff0 x (fun h => hx (@hSH x h)).
  by rewrite total_scalar_cutoff_off // h0 (bil0r (inner_bilinear hY)).
have hN := @real_total_integral_scale R E mu (measure_restrict_is_measure hm half) _ (-d) (-1) eVol.
rewrite mulN1r opprK in hN.
apply: (measure_integral_graph_equivalent _ hN)=> x z.
by rewrite !real_total_integrand_graph -[(-g0)]scaleN1r (bilZl (inner_bilinear hY)) scalar_scaleE !mulN1r opprK.
Qed.
End BoundaryNormalQuadraticEquation.
