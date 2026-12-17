(** Federer (1969), 4.3.14, p. 453: the variation scales by degree.
    The radial vector belongs to the plane of the orientation almost
    everywhere, and radial contraction recovers the original orientation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerProductUP
  InnerNorm InnerMetric InnerNormDifferential InnerNormalization
  HilbertFormCompactness ExteriorAlgebra ExteriorPowers ExteriorGrading GradedComponents
  AlternatingForms OneFormLinear OneFormIdentification ModuleQuotient AssociatedSubspace LeftInteriorHom
  InteriorOneDegree InteriorDualDecomposition OneCovectorInterior
  CurrentSpaces CurrentDomain CurrentIntegrationCriterion CurrentDilation
  CurrentOrientationSealed CurrentOrientationAlmost CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws EuclideanFullDomainMeasure
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  IntegralCurrentClassesUP MeasureUP MeasureBasic
  MeasurePushforward MeasureScaleIntegral MeasureAlmostUP MeasureAlmostBasic
  MeasureDensityUP MeasureDensity MeasureDensityNullSets HausdorffMeasure
  HausdorffCountableNull MetricDensities PartialFunctionUP PartialFunctionBasic MeasureApproximateTangentUP
  CurrentTangentLocallyRectifiableDensity CurrentOrientedCone
  CurrentConeDirectionalDensity CurrentConeTangentData CurrentConeRadialCovector.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hN).
Local Notation IT := (inner_metric_space ip).
Local Notation U := (@setT X).
Local Notation hU := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Local Notation UD := (current_domain R n U).
Local Notation C m := (@current_space R h2 n U hU m).
Local Notation Rep m := (@is_integration_representable_current R h2 n m U hU).
Local Notation G m T hT := (@CurrentOpenAmbientVariation.value R h2 n m U hU T hT).
Local Notation O m T hT := (@CurrentOrientation.value R h2 n m U hU T hT).
Local Notation pt x := (@euclidean_full_domain_point R n x).

(** Federer (1969), 4.3.14, p. 453, first use of 4.2.8, p. 405.
    The support-free measure identity applies to every ambient set. *)
Lemma current_cone_variation_homogeneous m (T : C m) (hT : Rep m T) :
  is_oriented_current_cone T -> forall (a : R), 0<a -> forall E : set X,
    G m T hT ((fun x => a *: x) @` E) = ((a^+m)%:E * G m T hT E)%E.
Proof.
move=> hC a ha E.
pose S := @current_dilation R h2 n m a ha T.
pose hS := @federer_4_2_8_representable R h2 n m a ha T hT.
have hMass := @federer_4_2_8 R h2 n m a ha T hT hS.
rewrite (current_dilation_variation_congruence hS hT (hC a ha)) in hMass.
rewrite !current_open_ambient_variation_actual /measure_pushforward {1}hMass
  /measure_scale /measure_pushforward.
congr ((a^+m)%:E * _)%E; congr (NormalisedCurrent.measure hT _).
apply: funext=> x; apply: propext; split.
- move=> [y hy e]; have hEq : a *: y = a *: set_val x := e.
  have ha0 : a != 0 by rewrite (gt_eqF ha).
  change (E (set_val x)).
  by rewrite -(scalerI ha0 hEq).
- by move=> hx; exists (set_val x).
Qed.

(** Federer (1969), 4.3.14, p. 453, uses the radial direction in
    [Tan^m(||C||,x)]. The plane of [C] is the plane of the orienting
    vector by 4.1.28(5), p. 385, with 1.6.1, p. 23. *)
Definition current_has_radial_orientation m (T : C m) (hT : Rep m T) : Prop :=
  measure_almost_everywhere (G m T hT) [set x : XT |
    exists v : exterior_power X m,
      partial_function_graph (O m T hT) (pt x) v /\ FedererSimple.T v x].

(** Federer (1969), 4.1.7, pp. 357–358: the representing total
    field agrees almost everywhere with the actual partial orientation
    used in the radial tangency of 4.3.14, p. 453. *)
Lemma current_cone_auxiliary_radial_orientation m (T : C m) (hT : Rep m T) :
  current_has_radial_orientation hT ->
  measure_almost_everywhere (@NormalisedCurrent.measure R h2 n m U hU T hT)
    [set x : UD | FedererSimple.T (@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT x)
      (set_val x)].
Proof.
move=> hC.
pose nu := @NormalisedCurrent.measure R h2 n m U hU T hT.
pose xi := @NormalisedCurrent.auxiliary_density R h2 n m U hU T hT.
have hNu := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n m U hU T hT)).
rewrite /current_has_radial_orientation /measure_almost_everywhere
  current_open_ambient_variation_actual /measure_pushforward in hC.
have hAt : measure_almost_everywhere nu [set z : UD | exists v : exterior_power X m,
    partial_function_graph (O m T hT) z v /\ FedererSimple.T v (set_val z)].
  rewrite /measure_almost_everywhere.
  apply: (measure_null_subset hNu _ hC)=> z hz.
  change (~ exists v : exterior_power X m,
    partial_function_graph (O m T hT) (pt (set_val z)) v /\ FedererSimple.T v (set_val z)).
  have e : pt (set_val z) = z by apply: val_inj.
  by rewrite e.
have hOrient := @current_orientation_normalised_agreement R h2 n m U hU T hT.
apply: (measure_almost_everywhere_mono hNu _ (measure_almost_everywhere_and hNu hOrient hAt)).
move=> z [hz [v [hv hPlane]]].
have e : v = xi z := partial_function_single_valued hv hz.
change (FedererSimple.T (xi z) (set_val z)).
by rewrite -e.
Qed.

Lemma current_cone_radial_orientation m (T : C m) (hT : Rep m T) :
  (0 < m)%N -> @is_locally_rectifiable_current R h2 n U hU m T ->
  is_oriented_current_cone T -> current_has_radial_orientation hT.
Proof.
move=> hm hR hC.
have hG := @current_open_ambient_variation_measure R h2 n m U hU T hT.
have hAt := @current_cone_locally_rectifiable_tangent_data R h2 n m T hT hm hR.
apply: (measure_almost_everywhere_mono hG _ hAt)=> x [v [q [hq [hv [hD hTan]]]]].
exists v; split=> //.
have [_ hLow] := (metric_density_graph _ _ _ _).1 hD.
have hHalf : ((1/2 : R)%:E < @lower_metric_density R XT m (G m T hT) x)%E.
  rewrite hLow lte_fin.
  have hqR : (1 <= (q%:R : R)) by rewrite ler1n.
  lra.
have hx := @current_cone_directional_density R X N hN m (G m T hT) hG
  (current_cone_variation_homogeneous hT hC) x (1/2) ltac:(by lra) hHalf.
by rewrite hTan in hx.
Qed.

(** Federer (1969), 4.1.28, p. 385, and 2.10.2(1), p. 171:
    the positive-degree variation assigns zero mass to the origin.
    The density transfer is 2.4.10, p. 85. *)
Lemma current_cone_positive_degree_origin_null m (T : C m) (hT : Rep m T) :
  (0 < m)%N -> @is_locally_rectifiable_current R h2 n U hU m T ->
  G m T hT [set 0] = 0%E.
Proof.
move=> hm hR.
pose H := @hausdorff_measure R IT m.
have h := @current_tangent_locally_rectifiable_density_all R h2 n m T hT hR.
have hd : is_measure_density H (@metric_density R XT m (G m T hT)) (G m T hT).
  by rewrite {2}h; apply: measure_with_density_laws.
exact: (@measure_density_null_set R X H (G m T hT)
  (@hausdorff_measure_is_measure R IT m) _ _ hd
  (@hausdorff_positive_degree_singleton_zero R IT m 0 hm)).
Qed.

(** Federer (1969), 4.3.14, p. 453, the orientation identity
    from 1.5.3, p. 23. The first term of the dual decomposition is
    zero because the radial vector belongs to the associated plane. *)
Lemma current_cone_radial_vector_split k (x : X) (v : exterior_power X k.+1) :
  x != 0 -> FedererSimple.T v x ->
  v = v_wedge (inner_normalize ip x)
    (positive_one_covector_interior h2 v (current_cone_radial_covector x)).
Proof.
move=> hx hPlane.
pose e := inner_normalize ip x.
pose a := current_cone_radial_covector x.
have eA : one_hom a e = 1.
  rewrite /a /current_cone_radial_covector one_formK.
  change ((N x)^-1 * (@euclidean_inner_product R n x e) = 1).
  have heE : x = N x *: e := esym (inner_normalizeK ip hx).
  have hB : @euclidean_inner_product R n x e = N x.
    rewrite {1}heE (bilZl (inner_bilinear ip)).
    change (N x * @euclidean_inner_product R n e e = N x).
    by rewrite /e (inner_normalize_square ip hx) mulr1.
  by rewrite hB mulVf // inner_norm_eq0.
have he : FedererSimple.T v e.
  apply/(@FedererSimple.TE R X k.+1 v e).
  exact: (@FedererSimple.associated_scale R X k.+1 v (N x)^-1 x hPlane).
have hW : v_wedge e v = 0.
  apply: val_inj.
  change (component_val (v_wedge e v) = component_val (0 : exterior_power X k.+2)).
  rewrite v_wedgeE linear0.
  exact: (@FedererSimple.associated_left R X k.+1 v e).1 he.
have hDecomp := @dual_interior_decomposition R h2 X e a eA k v.
rewrite hW in hDecomp.
have hAlpha0 : left_alpha h2 a (0 : exterior_power X k.+2) = 0.
  apply: val_inj.
  change (component_val (left_alpha h2 a (0 : exterior_power X k.+2)) =
    component_val (0 : exterior_power X k.+1)).
  by rewrite left_alphaE !linear0 (bil0l (@left_interior_hom_bilinear R h2 X)).
have hAlpha : left_alpha h2 a v = positive_one_covector_interior h2 v a.
  apply: val_inj.
  change (component_val (left_alpha h2 a v) = component_val (positive_one_covector_interior h2 v a)).
  by rewrite left_alphaE positive_one_covector_interior_value.
by rewrite hAlpha0 add0r hAlpha in hDecomp.
Qed.
End CurrentConeRadialOrientation.
