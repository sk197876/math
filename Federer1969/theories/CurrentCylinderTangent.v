(** Federer (1969), 4.3.15, p. 455. The original orienting
    fields of positive-degree locally rectifiable cylinders
    contain the cylinder direction almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanAdditiveGroup
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GradedComponents ExteriorGrading ExteriorPowers ExteriorHomogeneousProducts
  InteriorOneDegree AssociatedSubspace
  CurrentSpaces CurrentDomain CurrentIntegrationCriterion EuclideanFullDomainMeasure
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws CurrentOrientationSealed
  CurrentOrientationAlmost NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP IntegralCurrentClassesUP
  MetricDensities MeasureApproximateTangentUP PartialFunctionUP MeasureUP MeasureBasic
  MeasurePushforward MeasureAlmostUP MeasureAlmostBasic
  CurrentOrientedCylinder CurrentCylinderVariation CurrentCylinderDirectionalDensity
  CurrentConeTangentData.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderTangent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X j).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation M := (real_norm_metric_space hN).
Local Notation U := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU j).
Local Notation Rep := (@is_integration_representable_current R h2 n j U hU).
Local Notation G T hT := (@CurrentOpenAmbientVariation.value R h2 n j U hU T hT).
Local Notation O T hT := (@CurrentOrientation.value R h2 n j U hU T hT).
Local Notation pt x := (@euclidean_full_domain_point R n x).
Variable u : X.

(** Source for [current_cylinder_tangent]: the wedge condition
    in Federer 4.3.15, p. 455, measured by the actual variation
    and using the maximal original orientation of 4.1.7, p. 357. *)
Definition current_cylinder_tangent (T : C) (hT : Rep T) : Prop :=
  measure_almost_everywhere (G T hT) [set x : M | exists v : V,
    partial_function_graph (O T hT) (pt x) v /\
    exterior_product (exterior_first_inclusion X u) v = 0].

(** The orientation plane in 4.1.28(5), p. 385, is the actual
    approximate tangent cone at almost every point. The axial
    direction from 3.2.16, pp. 252–253, then belongs to it,
    and the wedge identity is 1.6.1, p. 23. This is the
    necessity of the first wedge condition in 4.3.15, p. 455. *)
Theorem current_cylinder_rectifiable_tangent (T : C) (hT : Rep T) :
  (0 < j)%N -> @is_locally_rectifiable_current R h2 n U hU j T ->
  @is_oriented_current_cylinder R h2 n j u T -> @current_cylinder_tangent T hT.
Proof.
move=> hj hR hC.
pose mu := G T hT.
have hm := @current_open_ambient_variation_measure R h2 n j U hU T hT.
have hInv := @current_cylinder_translation_variation R h2 n j u T hT hC.
apply: (@measure_almost_everywhere_mono R M mu hm _ _ _
  (@current_cone_locally_rectifiable_tangent_data R h2 n j T hT hj hR)).
move=> x [v [k [hk [hv [hD hPlane]]]]].
exists v; split; first exact hv.
have hkR : 0 < (k%:R : R) by rewrite ltr0n.
have hTwo : 0 < (2 : R) by rewrite ltr0n.
have hPos : 0 < (k%:R/2 : R) := divr_gt0 hkR hTwo.
have hLt : ((k%:R/2)%:E < @lower_metric_density R M j mu x)%E.
  rewrite ((metric_density_graph _ _ _ _).1 hD).2 lte_fin.
  lra.
have hTan := @current_cylinder_directional_density R X N hN j mu x u
  (k%:R/2) hm hInv hPos hLt.
rewrite hPlane in hTan.
have hLeft := (@FedererSimple.associated_left R X j v u).1 hTan.
apply: val_inj.
change (component_val (exterior_product (exterior_first_inclusion X u) v) =
  component_val (0 : exterior_power X (1+j))).
rewrite exterior_productE linear0 first_inclusion_val.
exact hLeft.
Qed.

(** The density used in the original integral formula agrees
    with the orientation of Federer 4.1.7, p. 357, on a set
    of full variation. This transfers the wedge condition in
    4.3.15, p. 455, to an ordinary integrand. *)
Lemma current_cylinder_auxiliary_tangent (T : C) (hT : Rep T) :
  @current_cylinder_tangent T hT ->
  measure_almost_everywhere (@NormalisedCurrent.measure R h2 n j U hU T hT)
    [set x : UT |
      exterior_product (exterior_first_inclusion X u)
        (@NormalisedCurrent.auxiliary_density R h2 n j U hU T hT x) = 0].
Proof.
move=> hC.
pose mu := @NormalisedCurrent.measure R h2 n j U hU T hT.
pose xi := @NormalisedCurrent.auxiliary_density R h2 n j U hU T hT.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n j U hU T hT)).
rewrite /current_cylinder_tangent /measure_almost_everywhere
  current_open_ambient_variation_actual /measure_pushforward in hC.
have hAt : measure_almost_everywhere mu [set z : UT | exists v : V,
    partial_function_graph (O T hT) z v /\ exterior_product (exterior_first_inclusion X u) v = 0].
  rewrite /measure_almost_everywhere.
  apply: (measure_null_subset hm _ hC)=> z hz.
  change (~ exists v : V, partial_function_graph (O T hT) (pt (set_val z)) v /\
    exterior_product (exterior_first_inclusion X u) v = 0).
  have e : pt (set_val z) = z by apply: val_inj.
  by rewrite e.
have hOrient := @current_orientation_normalised_agreement R h2 n j U hU T hT.
apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_and hm hOrient hAt)).
move=> x [hx [v [hv hW]]].
have e : v = xi x := @partial_function_single_valued UT V (O T hT) x v (xi x) hv hx.
change (exterior_product (exterior_first_inclusion X u) (xi x) = 0).
by rewrite -e.
Qed.
End CurrentCylinderTangent.
