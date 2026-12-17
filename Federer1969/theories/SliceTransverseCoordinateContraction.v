(** Federer (1969), 4.3.11, p. 449: the coordinate projection in the
    last paragraph gives the ordinary vertical density in the
    contraction formula 4.3.8(1), p. 444. Its approximate differential
    is the linear projection by 3.2.16, pp. 253–254. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormDifferentialLinear NormFiniteLinearBound HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology InnerMetric InnerNorm FiniteCoordinates FiniteSpans
  ExteriorGrading GradedComponents ExteriorHomogeneousProducts ExteriorMaps ExteriorAlgebra
  FiniteExteriorPowers ExteriorNorm ExteriorFrameUnitNorm SimpleProducts SimpleElementary
  AssociatedSubspace SubspaceCarrier ModuleQuotient
  LeftInterior CurrentVectorContraction
  AlternatingForms AlternatingDual EuclideanBlockLinearMaps EuclideanLebesgueDimensions
  EuclideanHausdorffLebesgue HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureApproximateTangentUP MeasureApproximateDifferentialUP
  MeasureApproximateDifferentialUniqueness MetricDensityZeroPowerMass PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction SmoothCompactSet CurrentRectifiableFieldUP MapSliceBallForm
  SliceRectifiableDifferential SliceRectifiableContractionTest SliceTransverseCoordinateOrientation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateContraction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k : nat.
Local Notation m := (n+k)%N.
Local Notation d := (k+n)%N.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XI := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation p := (@euclidean_first_block_map R n k).
Local Notation j := (@euclidean_last_injection_map R n k).
Local Notation top a := (e_lambda (@coordinate_basis R a) (ord_tuple a)).
Local Notation Etop := (exterior_reindex (addnC n k) (top m)).
Local Notation vertical := (exterior_power_map (hom_as_linear j) k (top k)).
Local Notation Omega := (@map_slice_volume_form R h2 n).
Local Notation H := (@hausdorff_measure R XI d).
Local Notation hH := (@hausdorff_measure_is_measure R XI d).

Variable U : set X.
Variable K : smooth_compact_set hNX U.
Variable theta : X -> R.
Local Notation xi := (fun x : X => theta x*:Etop).
Local Notation W := (current_rectifiable_field_locus xi).
Local Notation mu := (measure_restrict H W).
Local Notation g := (partial_function_source_restrict W (partial_function_total p)).
Hypothesis hXi : @is_current_rectifiable_field R h2 m d U K xi.

(** Source for [slice_transverse_coordinate_approximate_differential]:
    the projection of Federer 4.3.11, p. 449, is the actual
    representative of the approximate differential of 3.2.16, p. 253. *)
Local Lemma slice_transverse_coordinate_approximate_differential x :
  has_measure_approximate_differential NY hNX mu d g x p.
Proof.
exists setT,p; split.
- apply: (@norm_differential_linear R X Y NX NY hNX hNY setT x p).
  + exact: norm_full_domain_interior.
  exact: (@norm_finite_linear_bounded R X Y NX NY hNX hNY m
    (@coordinate_basis R m) (@coordinate_basisP R m) p).
pose F := partial_function_source_restrict setT (partial_function_total p).
pose E := ~` partial_function_agreement g F.
have hNull : mu E = 0%E.
  rewrite /measure_restrict.
  have e : W `&` E = set0.
    apply/seteqP; split=> x'; last by move=> [].
    move=> [hx hn]; apply: hn.
    exists (p x'); split.
    + exact: (conj hx (erefl _)).
    + exact: (conj Logic.I (erefl _)).
  by rewrite e (measure_empty hH).
exact: (@null_set_metric_density_zero R (real_norm_metric_space hNX) d mu E x
  (measure_restrict_is_measure hH W) hNull).
Qed.

(** Source for [slice_transverse_coordinate_contraction]: the
    coordinate value of the bounded Baire contraction in Federer
    4.3.8(1), p. 444, with the oriented vertical volume of 4.3.11,
    p. 449. This includes the vanishing field off the carrier. *)
Theorem slice_transverse_coordinate_contraction (a : Y -> R) :
  measure_almost_everywhere H [set x |
    @slice_rectifiable_contraction_field R h2 m n k xi p (fun y=>a y*:Omega) x =
    (a (p x)*theta x)*:vertical].
Proof.
have hOutside := (measure_almost_everywhere_on_implication H W _).1
  (current_rectifiable_field_tangent hXi).
apply: (@measure_almost_everywhere_mono R X H hH _ _ _ hOutside)=> x hx.
have hTopSpace : [set v | FedererSimple.T Etop v] = setT.
  apply/seteqP; split; first exact: subsetT.
  move=> v _.
  have hSpan : in_finite_span (@coordinate_basis R m) v.
    exists (fun i=>v i).
    exact: esym (@euclidean_coordinate_expansion R m v).
  have hTan := @product_associated_span R X m (@coordinate_basis R m) v hSpan.
  change (FedererSimple.T (top m) v) in hTan.
  change (wedge (component_val Etop) (exterior_generator v) = 0).
  rewrite exterior_reindexE; exact: hTan.
have hOrient : exterior_reindex (addnK n k)
    (left_interior h2 (leq_addl k n) Etop (A_m_dual (hom_as_linear p) Omega)) = vertical.
  apply: val_inj.
  change (component_val (exterior_reindex (addnK n k)
    (left_interior h2 (leq_addl k n) Etop (A_m_dual (hom_as_linear p) Omega))) = component_val vertical).
  have h := congr1 component_val (@slice_transverse_coordinate_orientation R h2 n k).
  rewrite /current_vector_contraction exterior_reindexE left_interiorE in h.
  by rewrite exterior_reindexE left_interiorE exterior_reindexE.
change (@slice_rectifiable_contraction_field R h2 m n k xi p (fun y=>a y*:Omega) x =
  (a (p x)*theta x)*:vertical).
case: (eqVneq (theta x) 0)=> ht.
- rewrite /slice_rectifiable_contraction_field ht mulr0 !scale0r.
  have hZero := lin0 (@exterior_reindex_linear R X (d-n)%N k (addnK n k)).
  by rewrite (bil0l (@left_interior_bilinear R h2 X n d (leq_addl k n))) hZero.
have hXT : measure_approximate_tangent_cone hNX mu d x = setT.
  have hTopNe : Etop != 0.
    apply/eqP=> hZero.
    have hTop : top m = 0.
      apply: val_inj; have h0 := congr1 component_val hZero.
      by rewrite exterior_reindexE in h0.
    have hNorm := @euclidean_top_product_unit_norm R h2 m.
    by move: hNorm; rewrite hTop exterior_norm_zero=> /eqP; rewrite eq_sym oner_eq0.
  have hW : W x by change ((theta x)*:Etop!=0); rewrite scaler_eq0 (negbTE ht) (negbTE hTopNe).
  rewrite (hx hW).2 -hTopSpace; apply/seteqP; split=> v hv.
  - exact: (associated_scale_nonzero Etop ht v).1 hv.
  - exact: (associated_scale_nonzero Etop ht v).2 hv.
have hD := @slice_transverse_coordinate_approximate_differential x.
have hChoice := @slice_rectifiable_differential_spec R m n d xi p x (ex_intro _ p hD).
have hEqual : @slice_rectifiable_differential R m n d xi p x = p.
  apply: hom_ext=> v.
  apply: (@measure_approximate_linear_maps_agree_on_cone R X Y NX NY hNX hNY mu d g x _ p
    (measure_restrict_is_measure hH W) hChoice hD v).
  by rewrite hXT.
rewrite /slice_rectifiable_contraction_field hEqual linearZ
  (bilZl (@left_interior_bilinear R h2 X n d (leq_addl k n)))
  (bilZr (@left_interior_bilinear R h2 X n d (leq_addl k n))) !scalerA.
have hScale := linZ (@exterior_reindex_linear R X (d-n)%N k (addnK n k)).
rewrite hScale hOrient.
by rewrite mulrC.
Qed.
End CoordinateContraction.
