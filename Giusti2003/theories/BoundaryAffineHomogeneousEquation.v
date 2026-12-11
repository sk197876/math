(** Giusti (2003), section 10.2, equation (10.25).
    A constant differential satisfies the signed homogeneous
    equation on the upper half-space.  Apply integration by
    parts to the linear map whose second derivatives vanish. *)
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
From Giusti2003 Require Import BoundaryRoundPatchMeasure.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryAffineHomogeneousEquation.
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

Theorem giusti_10_25_constant_differential_equation (L : H) (theta : X -> Y) :
  is_elliptic_system_test half theta ->
  is_measure_integral mu (real_total_integrand (fun x => elliptic_form_value A L (D theta x))) 0.
Proof.
move=> hTheta.
have hFull := @elliptic_test_whole_extension R m k half theta hTheta.
have hL := @norm_finite_linear_bounded R X Y NX NY GX GY m e (@coordinate_basisP R m) L.
have hIn x (_ : setT x) := @norm_full_domain_interior R X NX x.
have hDiff x := @norm_differential_linear R X Y NX NY GX GY setT x L (hIn x Logic.I) hL.
have hLC := @norm_class_linear R X Y NX NY GX GY setT L 2%N hIn hL.
have hOp : @is_elliptic_operator_value R m k A setT L (fun _ => 0).
  apply: (@elliptic_operator_of_partials R m k A setT L _ (fun i _ => L (e i))
    (fun _ _ _ => 0) hLC).
  - move=> i x _; exact: (@norm_differential_partial R m Y NX NY GX GY setT L x L (hDiff x) i).
  - move=> i j x _.
    have hConst := @norm_differential_constant R X Y NX NY GX GY setT x (L (e j)) (hIn x Logic.I).
    have h := @norm_differential_partial R m Y NX NY GX GY setT (fun _ => L (e j)) x 0 hConst i.
    by rewrite hom_zeroE in h.
  move=> x _; rewrite /elliptic_symbol_core.
  symmetry; apply: big1=> i _; apply: big1=> j _; apply: big1=> i' _; apply: big1=> l _.
  by rewrite (bil0l (inner_bilinear hY)) mulr0 scale0r.
have [b [hB hLoad]] := @federer_5_2_11_integration_by_parts R m k A L hLC theta hFull _ hOp.
have hZero : is_measure_integral Leb (real_total_integrand (fun x => @euclidean_inner_product R k 0 (theta x))) 0.
  apply: (measure_integral_graph_equivalent _ (@real_total_zero_integral R E Leb hm))=> x z.
  by rewrite !real_total_integrand_graph (bil0l (inner_bilinear hY)).
have eB := measure_integral_unique hLoad hZero.
have hb : b=0 by apply/eqP; have /eqP h := EFin_inj eB; rewrite oppr_eq0 in h.
rewrite /is_elliptic_energy in hB.
have hB0 : is_measure_integral Leb (real_total_integrand (fun x => elliptic_form_value A L (D theta x))) 0.
  rewrite hb in hB.
  have h := (@real_subset_integral_total R E Leb setT _ _ _ (fun _ _ => erefl)
    (fun _ hf => False_rect _ (hf Logic.I))).1 hB.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite !real_total_integrand_graph (@current_map_differential_unique R m k setT L x L (hDiff x)).
apply: (@restricted_real_integral_cutoff_iff R E Leb hm half _ _ (@giusti_10_3_half_space_measurable R n)).2.
apply: (measure_integral_graph_equivalent _ hB0)=> x z.
rewrite !real_total_integrand_graph.
case: (pselect (half x))=> hx; first by rewrite total_scalar_cutoff_on.
have hD0 := (@elliptic_test_restricted_gradient R m k half theta hTheta).2 x hx.
by rewrite total_scalar_cutoff_off // hD0 (bil0r (elliptic_form_symmetric_bilinear A).1).
Qed.
End BoundaryAffineHomogeneousEquation.
