(** Federer (1969), 4.1.31, p. 391:
    in the diffeomorphism case of
    4.1.30 the intrinsic normalized summand
    is the normalized actual exterior
    differential of the unit orientation.
    Keep the actual approximate-tangent domain;
    do not fill exceptional graph values. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP NormDifferentialEnlarge NormClassOneUP NormRegularity
  NormDiffeomorphismUP InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps
  ExteriorGrading ExteriorMaps ExteriorNorm FiniteExteriorPowers
  AssociatedSubspace CurrentMapDifferential CurrentClassOneCompactPlateau
  NormDiffeomorphismActualDifferentialInverse PartialFunctionUP
  PartialFunctionBasic PartialFunctionSourceRestriction
  MeasureUP MeasureRestriction HausdorffMeasure MeasureApproximateTangentUP
  MeasureApproximateDifferentialUP AmbientApproximateDifferentialRestriction
  PartialExteriorNormUP PartialExteriorMapUP PartialExteriorMapSealed
  PartialExteriorMapModel PartialExteriorSimpleTangent
  CurrentRectifiableNormalisedImageUP CurrentRectifiableNormalisedImageSealed
  SimpleUnitPartialLinearExteriorNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_unit_tangent_diffeomorphism_summand]:
    the actual summand of 4.1.30,
    p. 388, for the field
    transported in 4.1.31, p. 391.
    The original subset tangent equation
    is supplied only at the
    point where this conditional local
    identity is used; later compact
    localization supplies it almost everywhere. *)
Theorem current_unit_tangent_diffeomorphism_summand
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U V W : set (R_n R n)) (f g : R_n R n -> R_n R n)
    (hD : is_norm_diffeomorphism
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U V f g 1%N)
    (xi : R_n R n -> exterior_power (R_n R n) m) x :
  W x -> U x -> simple (xi x) ->
  exterior_norm h2 (@euclidean_inner_productP R n) (xi x) = 1 ->
  measure_approximate_tangent_cone
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) W) m x=
      [set v | FedererSimple.T (xi x) v] ->
  partial_function_graph (@CurrentRectifiableNormalisedImage.value R n n m W f xi) x
    ((exterior_norm h2 (@euclidean_inner_productP R n)
      (exterior_power_map (hom_as_linear (@current_map_differential R n n U f x)) m (xi x)))^-1*:
      exterior_power_map (hom_as_linear (@current_map_differential R n n U f x)) m (xi x)).
Proof.
move=> hW hU hSimple hUnit hTangent.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose H := @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose D := @current_map_differential R n n U f x.
pose value := exterior_power_map (hom_as_linear D) m (xi x).
pose d := partial_function_source_restrict [set v | FedererSimple.T (xi x) v]
  (partial_function_total D).
have hGraph v w : partial_function_graph d v w <-> FedererSimple.T (xi x) v /\ D v=w.
  reflexivity.
have hLinear : has_partial_linear_representative d.
  exists D=> v w hVW; exact: ((hGraph v w).1 hVW).2.
have hClass := (@norm_class_firstP R X X NX NX hNX hNX U f).1
  (norm_diffeomorphism_forward_class hD).
have hActual := @current_class_one_map_differential_actual R n n U f hClass x hU.
have hWhole := @norm_differential_enlarge R X X NX NX U (fun _=>True)
  f x D (fun _ _=>Logic.I) hActual.
have hApprox := @ambient_differential_restricted_approximate_graph R X X NX NX hNX hNX
  H m W f x D (@hausdorff_measure_is_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) hWhole.
rewrite hTangent in hApprox.
have hProof : h2=euclidean_two_nonzero R := Prop_irrelevance _ _.
have hUnitReal : exterior_norm (euclidean_two_nonzero R)
    (@euclidean_inner_productP R n) (xi x) = 1 by rewrite -hProof.
have hNorm := @simple_unit_partial_linear_exterior_norm R m n n (xi x) D d
  hSimple hUnitReal hGraph.
rewrite -hProof in hNorm.
have hNonzero : value!=0.
  have hLeft := @norm_diffeomorphism_actual_differential_left_inverse R n U V f g hD x hU.
  pose E := @current_map_differential R n n V g (f x).
  have hCancel := @exterior_power_mapK R X X (hom_as_linear D) (hom_as_linear E) hLeft m.
  apply/eqP=> hZero.
  have hOriginal := congr1 (exterior_power_map (hom_as_linear E) m) hZero.
  rewrite hCancel linear0 in hOriginal.
  have hOne := hUnit; rewrite hOriginal exterior_norm_zero in hOne.
  exact: (negP (oner_neq0 R)) (introT eqP (esym hOne)).
have hNormNonzero : exterior_norm h2 (@euclidean_inner_productP R n) value!=0.
  by rewrite exterior_norm_eq0.
have hInclusion v : FedererSimple.T (xi x) v ->
    measure_approximate_tangent_cone hNX (measure_restrict H W) m x v.
  by rewrite hTangent.
have [z hZ] := @partial_exterior_simple_tangent_value_exists R h2 X X m NX NX hNX
  (measure_restrict H W) (partial_function_source_restrict W (partial_function_total f)) x
  d hLinear (xi x) hApprox hSimple hInclusion.
have hValue : value=z := @partial_exterior_map_model_value R X X m d hLinear D
  (fun v w hVW => ((hGraph v w).1 hVW).2) (xi x) z hZ.
rewrite -hValue in hZ.
apply: (@CurrentRectifiableNormalisedImage.laws R n n m W f xi x _).2.
right; exists d,hLinear,(exterior_norm h2 (@euclidean_inner_productP R n) value),value.
split; first exact hW.
split; first exact hApprox.
split; first exact hNorm.
split; first exact hNormNonzero.
by split.
Qed.
