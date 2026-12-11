(** Federer (1969), 4.5.9(12), p. 489. For each compact characteristic
    piece of G the field of 4.3.8 on a height fibre is the constant
    horizontal coordinate vector on the piece, outside a fibre-null
    set for almost every height. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric InnerNorm
  InnerMetric
  InnerProductUP NormDifferentialUP NormDifferentialLinear NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanBlockCoordinates EuclideanLinearMaps
  EuclideanBlockLinearMaps EuclideanBlockLinear CoareaPerturbationBound
  AdjointUP ExteriorGrading FiniteExteriorPowers ExteriorMaps
  AssociatedSubspace SimpleVectors ExteriorFrameUnitNorm OperatorNormUP
  ExteriorOperatorNorm ExteriorHomogeneousProducts
  EuclideanLinearJacobian EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction MetricDensityZeroPowerMass
  MeasureApproximateDifferentialUP MeasureApproximateDifferentialUniqueness
  MeasureApproximateTangentUP NormDifferentialRestrictedApproximate
  MeasureApproximateJacobianUP MeasureApproximateJacobianLaws
  PartialExteriorTotalLinear CurrentRectifiableFieldUP
  SmoothCompactSet NormalTopForms MapSliceBallForm
  SliceRectifiableDifferential SliceRectifiableZeta SliceRectifiableTwoFibre
  MappingMultiplicity CoareaNullSourceAgreement LipschitzUP
  SubgraphHeightSliceMap SubgraphHeightSliceGeometry SubgraphHeightSliceField
  SubgraphHeightSliceOrientation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightSliceFieldValue.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R n).
Local Notation Line := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation IX := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation IL := (inner_metric_space (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation H := (@hausdorff_measure R IX N).
Local Notation Hn := (@hausdorff_measure R IX n).
Local Notation hH := (@hausdorff_measure_is_measure R IX N).
Local Notation F := (@subgraph_height_map R n).
Local Notation iota := (@euclidean_first_injection_map R n 1).
Local Notation orient :=
  ((-1 : R) ^+ n *: e_lambda (@coordinate_basis R N) (ord_tuple N)).
Local Notation horizontal := (exterior_power_map (hom_as_linear iota) n
  (e_lambda (@coordinate_basis R n) (ord_tuple n))).

(** Source for [subgraph_height_map_jacobian_one]: the height is an
    orthogonal projection, so J_1 is one by 1.7.7, p. 34, in the
    application of 4.3.8 on p. 489 of Federer 4.5.9(12). *)
Lemma subgraph_height_map_jacobian_one :
  @euclidean_linear_jacobian R N 1 1 F = 1.
Proof.
have hProjection : is_orthogonal_projection
    (@euclidean_inner_product R N) (@euclidean_inner_product R 1)
    (hom_as_linear F).
  exists (hom_as_linear (@euclidean_last_injection_map R n 1)); split.
  - move=> u v.
    change (euclidean_inner_product
      (@euclidean_block_join R n 1 (0, u))
      (@euclidean_block_join R n 1 (0, v)) = euclidean_inner_product u v).
    by rewrite euclidean_block_join_inner /= (bil0l
      (inner_bilinear (@euclidean_inner_productP R n))) add0r.
  - move=> u y.
    change (euclidean_inner_product u (F y) = euclidean_inner_product
      (@euclidean_block_join R n 1 (0, u)) y).
    rewrite -[in RHS](euclidean_block_splitK y) euclidean_block_join_inner /=.
    by rewrite (bil0l (inner_bilinear (@euclidean_inner_productP R n))) add0r.
exact: (operator_norm_unique
  (exterior_operator_normP (euclidean_two_nonzero R)
    (@euclidean_inner_productP R N) (@euclidean_inner_productP R 1)
    (@coordinate_basisP R N) (hom_as_linear F) 1)
  (exterior_projection_operator_norm_one (euclidean_two_nonzero R)
    (@euclidean_inner_productP R N) hProjection)).
Qed.

Variable A : set X.
Local Notation xi := (@subgraph_height_top_field R n A).
Local Notation W := (current_rectifiable_field_locus xi).
Local Notation HW := (measure_restrict H W).
Local Notation fW := (partial_function_source_restrict W
  (partial_function_total F)).
Local Notation zeta := (@slice_rectifiable_zeta R h2 N 1 n xi F).
Local Notation J := (@slice_rectifiable_jacobian R N 1 n xi F).

(** Source for [subgraph_height_top_approximate_differential]:
    the ambient slope of the height gives a differentiable
    representative on the whole space for 3.2.16, p. 253,
    as applied in the fibre computation of 4.5.9(12), p. 489. *)
Local Lemma subgraph_height_top_approximate_differential x :
  has_measure_approximate_differential NY hNX HW N fW x F.
Proof.
exists setT, F; split.
- apply: (@norm_differential_linear R X Line NX NY hNX hNY setT x F).
  + exact: norm_full_domain_interior.
  + exists 1; split; first exact: ler01.
    by move=> y; rewrite mul1r;
      exact: (@coarea_block_projection_norms R n 1 y).2.
- pose target := partial_function_source_restrict setT
    (partial_function_total F).
  pose off := ~` partial_function_agreement fW target.
  have hNull : HW off = 0%E.
    rewrite /measure_restrict.
    have e : W `&` off = set0.
      apply/seteqP; split=> x'; last by move=> [].
      move=> [hx hn]; apply: hn.
      exists (F x'); split.
      + exact: (conj hx (erefl _)).
      + exact: (conj I (erefl _)).
    by rewrite e (measure_empty hH).
  exact: (@null_set_metric_density_zero R XT N HW off x
    (measure_restrict_is_measure hH W) hNull).
Qed.

(** Source for [subgraph_height_top_zeta_value]: at a full-density
    point of the compact top field the ap Jacobian is one and
    the signed top contraction gives the horizontal vector of
    Federer 4.5.9(12), p. 489, by the field formula of 4.3.8. *)
Local Lemma subgraph_height_top_zeta_value x :
  W x -> simple (xi x) ->
  measure_approximate_tangent_cone hNX HW N x =
    [set v | FedererSimple.T (xi x) v] ->
  zeta x = horizontal.
Proof.
move=> hx hSimple hTangent.
have hAx : A x by
  move: hx; rewrite (@subgraph_height_top_field_locus R h2 n A).
have eXi : xi x = orient.
  by rewrite /subgraph_height_top_field; case: pselect.
have hFull : measure_approximate_tangent_cone hNX HW N x = setT.
  by rewrite hTangent eXi subgraph_height_top_orientation_space.
have hD := subgraph_height_top_approximate_differential x.
have hDiff := @full_cone_approximate_differential_total_graph
  R X Line NX NY hNX hNY HW N fW x F (measure_restrict_is_measure hH W)
  hD hFull.
have hJac : has_measure_approximate_jacobian HW N 1 fW x 1.
  exists (partial_function_total F); split; first exact: hDiff.
  rewrite -subgraph_height_map_jacobian_one.
  exact: partial_exterior_total_linear_norm.
have hSome : exists j, has_measure_approximate_jacobian HW N 1 fW x j.
  by exists 1.
have hSelected := xgetPex 0 hSome.
have hJ : J x = 1 := measure_approximate_jacobian_unique hSelected hJac.
have hChosen := @slice_rectifiable_differential_spec R N 1 N xi F x
  (ex_intro _ F hD).
have eD : @slice_rectifiable_differential R N 1 N xi F x = F.
  apply: hom_ext=> v.
  apply: (@measure_approximate_linear_maps_agree_on_cone R X Line
    NX NY hNX hNY HW N fW x _ F (measure_restrict_is_measure hH W)
    hChosen hD v).
  by rewrite hFull.
have hLocus : @slice_rectifiable_zeta_locus R N 1 n xi F x.
  split; first exact: hx.
  split; first exact: hSimple.
  split; first exact: hTangent.
  by rewrite hJ ltr01.
rewrite (@slice_rectifiable_zetaE R h2 N 1 n xi F x hLocus)
  hJ invr1 scale1r eD
  subgraph_height_volume_pullback eXi.
exact: subgraph_height_slice_orientation.
Qed.

(** Source for [subgraph_height_top_zeta_almost]: the pointwise
    signed contraction identifies the 4.3.8 field at almost every
    top-dimensional point of the piece, Federer 4.5.9(12), p. 489. *)
Local Lemma subgraph_height_top_zeta_almost
    (K : smooth_compact_set hNX setT)
    (hField : @is_current_rectifiable_field R h2 N N setT K xi) :
  measure_almost_everywhere_on H W [set x | zeta x = horizontal].
Proof.
have hT := current_rectifiable_field_tangent hField.
apply: (measure_null_subset hH _ hT)=> x [hx hn].
split; first exact: hx.
move=> [hs ht]; apply: hn.
exact: subgraph_height_top_zeta_value hx hs ht.
Qed.

(** Source for [subgraph_height_top_fibre_field_almost]: the
    exceptional ambient null set for the signed orientation gives
    a null set on almost all fibres by 3.2.22, p. 258, in the
    application of 4.3.8 on p. 489 of Federer 4.5.9(12). *)
Lemma subgraph_height_top_fibre_field_almost
    (K : smooth_compact_set hNX setT)
    (hField : @is_current_rectifiable_field R h2 N N setT K xi) :
  measure_almost_everywhere (@euclidean_lebesgue_measure R 1) [set y |
    measure_almost_everywhere Hn [set x |
      @slice_rectifiable_fibre_field R h2 N 1 n xi F y x =
      if pselect (mapping_fibre F A y x) then horizontal else 0]].
Proof.
pose E := W `\` [set x | zeta x = horizontal].
have hNull : H E = 0%E := subgraph_height_top_zeta_almost hField.
have hLebE : @euclidean_lebesgue_measure R N E = 0%E.
  by rewrite -(@euclidean_hausdorff_spherical_lebesgue R N E).1.
have hLip : @is_metric_lipschitz R IX IL setT F.
  exists 1; split; first exact: ltr01.
  split; first exact: ler01.
  move=> x y _ _.
  rewrite !inner_metric_distanceE -linearB mul1r.
  exact: (@coarea_block_projection_norms R n 1 (x - y)).2.
have hF := @coarea_null_source_fibres_zero R N 1 F E
  (leq_addl n 1) hLip hLebE.
rewrite addnK in hF.
apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R 1)
  _ hF)=> y hy.
apply: (measure_null_subset (@hausdorff_measure_is_measure R IX n) _ hy).
move=> x hx.
change (~ (@slice_rectifiable_fibre_field R h2 N 1 n xi F y x =
  if pselect (mapping_fibre F A y x) then horizontal else 0)) in hx.
case: (pselect (F x = y))=> hHeight.
- case: (pselect (A x))=> hAx.
  + split; last exact: hHeight.
    have hWx : W x by rewrite (@subgraph_height_top_field_locus R h2 n A).
    split; first exact: hWx.
    move=> hz; apply: hx; rewrite /slice_rectifiable_fibre_field.
    case: (pselect (F x = y)) => // hHeight'.
    case: (pselect (mapping_fibre F A y x))=> hh; first exact: hz.
    exfalso; exact: hh (conj hAx hHeight).
  + exfalso; apply: hx.
    have hW : ~ W x by rewrite (@subgraph_height_top_field_locus R h2 n A).
    have hz : zeta x = 0.
      apply: (@slice_rectifiable_zeta_other R h2 N 1 n xi F x)=> hl.
      exact: hW hl.1.
    have hn : ~ mapping_fibre F A y x by move=> hh; exact: hAx hh.1.
    by rewrite /slice_rectifiable_fibre_field;
      case: (pselect (F x = y))=> // hHeight';
      case: (pselect (mapping_fibre F A y x))=> // hIn.
- exfalso; apply: hx.
  have hn : ~ mapping_fibre F A y x by move=> hh; exact: hHeight hh.2.
  by rewrite /slice_rectifiable_fibre_field;
    case: (pselect (F x = y))=> // hHeight';
    case: (pselect (mapping_fibre F A y x))=> // hIn.
Qed.
End SubgraphHeightSliceFieldValue.
