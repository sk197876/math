(** Federer (1969), 4.3.11, p. 449: a compactly supported scalar
    coefficient times the oriented coordinate top vector gives
    the rectifiable field of 4.1.30, p. 387. Its ambient tangent is
    the full coordinate plane by 3.2.19, pp. 255–256. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormMetricScaleContinuity HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology InnerMetric InnerNorm FiniteCoordinates
  ExteriorGrading GradedComponents ExteriorHomogeneousProducts FiniteExteriorPowers ExteriorFrameUnitNorm
  ExteriorNorm SimpleVectors SimpleElementary SimpleProducts AssociatedSubspace
  GrassmannSubspaces GrassmannDimensionInclusion
  HausdorffMeasure EuclideanLebesgueDimensions EuclideanHausdorffLebesgue
  EuclideanBoundedRectifiability EuclideanCompactLebesgueData RectifiableSetUP RectifiableFiniteHausdorffMass
  MetricBoundedClosureLaws SmoothCompactSet RectifiableDensityTangent
  MeasureUP MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic BorelRegularMeasureUP TopologicalBorel
  BorelFunctionUP BorelFunctionBasic MeasurableFunctionUP SummableRealFunctionUP
  CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  CurrentRectifiableFieldUP MapSliceMassBound RealMetricBackground.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateField.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation IX := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation E := (exterior_power X m).
Local Notation M := (@current_vector_mass R h2 m m).
Local Notation hM := (@current_vector_mass_real_norm R h2 m m).
Local Notation H := (@hausdorff_measure R IX m).
Local Notation hH := (@hausdorff_measure_is_measure R IX m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation top := (e_lambda (@coordinate_basis R m) (ord_tuple m)).
Variable U : set X.
Variable K : smooth_compact_set hNX U.
Variable theta : X -> R.
Hypotheses (hPositive : (0<m)%N)
  (hBorel : is_borel_function (fun x : IX => (theta x : real_line_metric R)))
  (hNorm : is_measure_summable Leb (real_total_integrand (fun x=>`|theta x|)))
  (hOff : forall x, ~smooth_compact_carrier K x -> theta x=0).
Local Notation xi := (fun x : X=>theta x*:top).
Local Notation W := (current_rectifiable_field_locus xi).

(** Source for [slice_transverse_top_scalar_field]: apply the actual
    field criteria of Federer 4.1.30, p. 387, to the coordinate
    coefficient of 4.3.11, p. 449. *)
Lemma slice_transverse_top_scalar_field : @is_current_rectifiable_field R h2 m m U K xi.
Proof.
have hTop : top != 0.
  by rewrite -(exterior_norm_eq0 h2 (@euclidean_inner_productP R m))
    (@euclidean_top_product_unit_norm R h2 m) oner_eq0.
have hTopSpace : [set v | FedererSimple.T top v] = setT.
  apply/seteqP; split; first exact: subsetT.
  move=> v _; apply: product_associated_span.
  exists (fun i=>v i).
  exact: esym (@euclidean_coordinate_expansion R m v).
have hNonzero x : W x <-> theta x != 0.
  by change ((theta x*:top)!=0 <-> theta x!=0); rewrite scaler_eq0 (negbTE hTop) orbF.
have hWK : W `<=` smooth_compact_carrier K.
  move=> x hx; apply/not_notP=> hOut.
  by have h := (hNonzero x).1 hx; rewrite hOff // eqxx in h.
have eH : H=Leb by apply: funext=> A; exact: (euclidean_hausdorff_spherical_lebesgue A).1.
have hW : measure_measurable H W.
  rewrite eH.
  have eW : W = (fun x : IX => (theta x : real_line_metric R)) @^-1` [set a | a!=0].
    apply/seteqP; split=> x; exact: (hNonzero x).1 || exact: (hNonzero x).2.
  rewrite eW; apply: (borel_regular_borel_measurable (euclidean_lebesgue_is_measure R m)
    (euclidean_lebesgue_borel_regular R m)).
  have hOpen : @open (real_line_metric R) [set a | a!=0].
    have -> : [set a : real_line_metric R | a!=0] = ~` [set (0:real_line_metric R)].
      apply/seteqP; split=> a.
      - change ((a!=0)->a<>0); move=> /eqP h; exact: h.
      change ((a<>0)->a!=0); by move=> h; apply/eqP.
    apply: closed_openC; apply: accessible_closed_set1; apply: hausdorff_accessible.
    exact: (@metric_hausdorff R (real_line_metric R)).
  exact: (borel_function_preimage hBorel (open_borel_set hOpen)).
have hRect : @is_measure_m_rectifiable R IX H m W.
  apply: rectifiable_hausdorff_measure_rectifiable; apply: euclidean_bounded_identity_rectifiable.
  exact: (@metric_bounded_subset R IX W (smooth_compact_carrier K) hWK
    (@euclidean_smooth_compact_bounded R m U K)).
constructor.
- rewrite eH.
  apply: (@map_slice_borel_total_measurable R IX (real_norm_metric_space hM) Leb
    (euclidean_lebesgue_is_measure R m)
    (borel_regular_borel_measurable (euclidean_lebesgue_is_measure R m) (euclidean_lebesgue_borel_regular R m))).
  exact: (@borel_function_composition IX (real_line_metric R) (real_norm_metric_space hM)
    (fun x=>(theta x:real_line_metric R)) (fun s : real_line_metric R=>s*:top) hBorel
    (continuous_borel_function (@real_norm_metric_scalar_orbit_continuous R E M hM top))).
- rewrite eH.
  have eM : (fun x=>M (xi x)) = (fun x=>`|theta x|).
    apply: funext=> x.
    by rewrite current_top_vector_euclidean_norm exterior_norm_scale
      (@euclidean_top_product_unit_norm R h2 m) mulr1.
  by rewrite eM.
- move=> x hx; by rewrite hOff // scale0r.
- exact: hRect.
- have hDensity := (@federer_3_2_19 R m m W hRect hW).1.
  apply: (measure_null_subset hH _ hDensity)=> x [hx hNot].
  split=> //; move=> [_ hF]; apply: hNot.
  have ht := (hNonzero x).1 hx.
  have hs : simple (xi x) := @simple_scale R X m top (theta x) hPositive
    (product_simple (@coordinate_basis R m)).
  split; first exact: hs.
  have hSpace : [set v | FedererSimple.T (xi x) v] = setT.
    rewrite -hTopSpace; apply/seteqP; split=> v hv.
    + exact: (associated_scale_nonzero top ht v).1 hv.
    + exact: (associated_scale_nonzero top ht v).2 hv.
  rewrite hSpace.
  have [P hP] := hF.
  have [e [he _]] := @simple_is_basis_product R h2 X m (xi x) hx hs.
  pose Q := @GrassmannSubspace R X m (FedererSimple.T (xi x)) (ex_intro _ e he).
  have hIncl v : grassmann_val P v -> grassmann_val Q v.
    move=> _; change ([set w | FedererSimple.T (xi x) w] v).
    by rewrite hSpace.
  rewrite hP -hSpace; apply/seteqP; split=> v hv.
  + exact: hIncl v hv.
  exact: (@grassmann_equal_dimension_inclusion R X m P Q hIncl v).2 hv.
Qed.

(** Source for [slice_transverse_reindexed_top_scalar_field]: the
    same field written in the slice convention m=k+n of 4.3.1,
    p. 437. The index equation leaves the exterior value unchanged. *)
Lemma slice_transverse_reindexed_top_scalar_field d (e : m=d) :
  @is_current_rectifiable_field R h2 m d U K (fun x=>theta x*:exterior_reindex e top).
Proof.
case: d / e; have hId : exterior_reindex (erefl m) top = top.
  apply: val_inj; exact: exterior_reindexE.
by rewrite hId; exact: slice_transverse_top_scalar_field.
Qed.
End CoordinateField.
