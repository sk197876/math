(** Giusti (2003), section 10.2, equations (10.29) and (10.31).
    In the interior an arbitrary affine field can be subtracted
    from the homogeneous comparison. Its contribution vanishes
    by the same integration by parts as in (10.25). *)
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
From Federer Require Import NormDifferentialSubtraction NormClassOneUP ConstantEllipticHarmonic
  RestrictedIntegralIdentity SummableRealArithmetic MeasureSubsetIntegral
  MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorAffineHarmonicComparison.
Variables (R : realType) (m k : nat).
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
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hUM : measure_measurable Leb (U : set E).
Local Notation mu := (measure_restrict Leb (U : set E)).
Local Notation hmu := (measure_restrict_is_measure hm (U : set E)).
Local Notation Du f := (@current_map_differential R m k U f).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation e := (@coordinate_basis R m).
Variable A : S_m H R^o 2.

Local Lemma giusti_10_29_interior_constant_differential_equation
    (L : H) (theta : X -> Y) :
  is_elliptic_system_test U theta ->
  is_elliptic_energy U (fun _ => A) (fun _ => L) (Du theta) 0.
Proof.
move=> hTheta.
have hFull := @elliptic_test_whole_extension R m k U theta hTheta.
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
have [hOn hOff] := @elliptic_test_restricted_gradient R m k U theta hTheta.
have hBOff x : ~U x -> elliptic_form_value A L (D theta x) = 0.
  by move=> hx; rewrite hOff // (bil0r (elliptic_form_symmetric_bilinear A).1).
apply: (@real_subset_integral_total R E Leb U _ _ _ _ hBOff).2.
- by move=> x hx; rewrite hOn.
exact hB0.
Qed.

Theorem giusti_10_29_interior_affine_harmonic_comparison (f : X -> Y) (L : H) :
  is_constant_elliptic_harmonic U A f ->
  let v := fun x => f x-L x in
  is_constant_elliptic_harmonic U A v /\
  forall x, U x -> Du v x = Du f x-L.
Proof.
move=> [hf hEq] v.
have hL := @norm_finite_linear_bounded R X Y NX NY GX GY m e (@coordinate_basisP R m) L.
have hLC j : norm_class GX GY U L j := @norm_class_linear R X Y NX NY GX GY U L j hU hL.
have hV j : norm_class GX GY U v j := norm_class_subtract (hf j) (hLC j).
have hD x (hx : U x) : Du v x = Du f x-L.
  have [Df hDf] := (@norm_class_firstP R X Y NX NY GX GY U f).1 (hf 1%N).
  have hD0 := norm_class_one_differential hDf hx.
  have e0 := current_map_differential_unique hD0.
  have hD1 := @norm_differential_linear R X Y NX NY GX GY U x L (@hU x hx) hL.
  have hSub := @norm_differential_subtract R X Y NX NY GX GY U f L x (Df x) L hD0 hD1.
  rewrite e0.
  exact: (@current_map_differential_unique R m k U v x (Df x-L) hSub).
split; last exact hD.
split; first exact hV.
move=> theta hTheta.
have hF := hEq theta hTheta.
have hL0 := @giusti_10_29_interior_constant_differential_equation L theta hTheta.
move: hF hL0; rewrite /is_elliptic_energy=> hF hL0.
have hF0 := (@restricted_integral_zero_extension_iff R E Leb hm U _ _ hUM).2 hF.
have hL1 := (@restricted_integral_zero_extension_iff R E Leb hm U _ _ hUM).2 hL0.
have hD0 := @real_total_integral_subtract R E mu hmu _ _ _ _ hF0 hL1.
rewrite subr0 in hD0.
rewrite /is_elliptic_energy.
apply: (@restricted_integral_zero_extension_iff R E Leb hm U _ _ hUM).1.
apply: (@measure_integral_almost_equal R E mu hmu _ _ _ hD0).
apply: (@measure_almost_everywhere_mono R E mu hmu _ _ _
  (@measure_restrict_almost_everywhere_set R E Leb hm U))=> x hx.
exists ((elliptic_form_value A (Du v x) (Du theta x))%:E).
by rewrite !real_total_integrand_graph hD // (bilBl (elliptic_form_symmetric_bilinear A).1).
Qed.
End InteriorAffineHarmonicComparison.
