(** Federer (1969), 4.5.6, pp. 478–479. At a positive
    zero-dimensional tangent of a characteristic boundary the
    marked point is an atom and the signed orientation has unit
    exterior norm and associated subspace {0}. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness ExteriorGrading ExteriorPowers ExteriorNorm
  SimpleZeroDegree
  AssociatedSubspace ModuleQuotient Bilinear ZeroDegreeCovectorNorm
  CurrentSpaces CurrentSupportGeometry CurrentDirac LocallyRectifiableZeroPoint
  CurrentDiracDensity CurrentDiracRadonRepresentation
  CurrentIntegrationCriterion
  CurrentRepresentableLinear CurrentOrientationSealed
  CurrentOpenAmbientVariationSealed
  EuclideanFullDomainMeasure IntegralCurrentClassesUP PartialFunctionUP
  MeasureUP
  MeasureScaleIntegral PointMassMeasure PositiveRadiusLimitCongruence
  MetricDensities MeasureApproximateTangentUP CurrentTangentDataGerm
  CurrentTangentDirac CurrentTangentDiracData.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenZeroTangentOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hInner).
Local Notation hNX := (inner_norm_real_norm hInner).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) => @norm_full_domain_interior R X
  NX x).
Local Notation C := (@current_space R h2 n F hF 0%N).
Local Notation V := (exterior_power X 0%N).
Local Notation Rep := (@is_integration_representable_current R h2 n 0%N F hF).
Local Notation O Q hQ := (@CurrentOrientation.value R h2 n 0%N F hF Q hQ).
Local Notation G Q hQ := (@CurrentOpenAmbientVariation.value R h2 n 0%N F hF Q
  hQ).
Local Notation pt x := (@euclidean_full_domain_point R n x).
Local Notation spt := (@current_support R h2 n F hF 0%N).
Local Notation delta := (@dirac_current R h2 n F hF).
Local Notation unit := (@current_scalar_multivector_unit R n).

(** Source for [gauss_green_zero_associated_singleton]:
    In degree zero the associated plane of a unit scalar vector is
    the singleton at the origin. This is the degree-zero case of
    the tangent-plane argument in Federer 4.5.6, p. 479. *)
Local Lemma gauss_green_zero_associated_singleton (v : V) :
  exterior_norm h2 hInner v = 1 -> [set x : X | FedererSimple.T v x] = [set 0].
Proof.
move=> hv.
pose c := @exterior_zeroth_inverse R X v.
have e : v = exterior_zeroth_inclusion X c := esym (exterior_zeroth_inverseK v).
have hc : c != 0.
  move: hv; rewrite e zeroth_exterior_scalar_norm => h.
  by rewrite -normr_gt0 h ltr01.
apply: funext=> x; apply: propext.
rewrite /set1 /= e.
exact: (@scalar_associated_zero R X c hc x).
Qed.

(** Source for [gauss_green_zero_tangent_orientation]: the
    scalar unit orientation and the exact tangent cone at a
    positive zero-dimensional boundary atom in Federer 4.5.6. *)
Theorem gauss_green_zero_tangent_orientation (T : C) (hT : Rep T)
    (b : X) (v : V) :
  @is_locally_rectifiable_current R h2 n F hF 0%N T ->
  (0 < @upper_metric_density R XT 0%N (G T hT) b)%E ->
  partial_function_graph (O T hT) (pt b) v ->
  exterior_norm h2 hInner v = 1 /\
  measure_approximate_tangent_cone hNX (G T hT) 0%N b = [set x | FedererSimple.T
    v x].
Proof.
move=> hLocal hE hv.
have [W [k [_ [hb [_ hGerm]]]]] :=
  @locally_rectifiable_zero_near_dirac R h2 n F hF T b F hLocal
    (@openT XT) Logic.I (@subset_refl X F).
pose c : R := k%:~R.
pose Q := c *: delta b.
have hQ0 := @current_dirac_representable R h2 n F hF b Logic.I.
have hQ : Rep Q.
  have := @represented_current_linear R h2 n 0%N F hF c
    (delta b) 0 hQ0 (@represented_current_zero R h2 n 0%N F hF).
  by rewrite addr0.
have hTQ : ~ spt (T-Q) b by move=> hx; exact: (hGerm b hx).2 hb.
have [eU eL eCone] := @current_tangent_germ_density_data R h2 n 0%N
  T Q hT hQ b hTQ.
have eQ := @current_tangent_scaled_dirac_variation R h2 n b c hQ.
have hc : c != 0.
  by move: hE; rewrite eU (@current_tangent_scaled_dirac_upper_density R h2 n b
    c hQ)
    lte_fin normr_gt0.
have hd : 0 < `|c| by rewrite normr_gt0.
have [hD hCone] := @current_tangent_positive_atom R n b `|c| hd.
have hDQ : partial_function_graph (@metric_density R XT 0%N (G Q hQ)) b `|c|%:E.
  by rewrite eQ.
have hDT : partial_function_graph (@metric_density R XT 0%N (G T hT)) b `|c|%:E.
  by rewrite metric_density_graph eU eL -metric_density_graph.
have [w [ew hw]] := @current_tangent_scaled_dirac_orientation R h2 n b c hQ hc.
have ev := @current_tangent_germ_weighted_orientation R h2 n 0%N T Q hT hQ b hTQ
  `|c| v w hDT hDQ hv hw.
have hNorm : exterior_norm h2 hInner v = 1.
  have h := congr1 (fun z : V => exterior_norm h2 hInner z) (eq_trans ev ew).
  rewrite !exterior_norm_scale (ger0_norm (normr_ge0 c))
    /current_scalar_multivector_unit zeroth_exterior_scalar_norm normr1 mulr1 in
      h.
  have := congr1 (fun t : R => `|c|^-1 * t) h.
  by rewrite /= mulrA mulVf ?gt_eqF // mul1r.
split; first exact hNorm.
by rewrite eCone eQ hCone (gauss_green_zero_associated_singleton hNorm).
Qed.
End GaussGreenZeroTangentOrientation.
