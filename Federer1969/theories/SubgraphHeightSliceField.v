(** Federer (1969), 4.5.9(12), p. 489. A compact piece of the signed
    characteristic top current is the original Hausdorff density with
    a constant signed orientation on the piece. This supplies the
    compact rectifiable fields to which 4.3.8 applies. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric InnerNorm
  InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates LinearBasis DualityBasis Annihilator ExteriorGrading
  FiniteExteriorPowers
  SimpleVectors SimpleElementary SimpleProducts SimpleDimensionCriterion
  AssociatedSubspace GrassmannSubspaces GrassmannDimensionInclusion
  ExteriorMaps AlternatingPairing
  HausdorffMeasure EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  EuclideanCompactLebesgueData EuclideanBoundedRectifiability
  MetricBoundedClosureLaws RealSubsetIntegralGraph
  RealSubsetCharacteristicIntegral
  MeasureIntegralGraphEquivalence
  RectifiableSetUP RectifiableFiniteHausdorffMass RectifiableDensityTangent
  RectifiableTangentPlaneUP MeasureApproximateTangentUP
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureCharacteristicIntegral MeasureSubsetIntegral MeasureIntegralUP
  MeasurableTotalBasic MeasurableTotalCutoff
  SummableRealFunctionUP SummableRealArithmetic
  PartialFunctionUP CharacteristicFunctionUP CharacteristicFunctionSealed
  CurrentSpaces CurrentCoefficientNorms EuclideanTopCurrentMass SmoothCompactSet
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP CurrentPointEvaluation
  NormalTopSlabForm SubgraphCurrentBoundary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightSliceField.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation IX := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation H := (@hausdorff_measure R IX N).
Local Notation Leb := (@euclidean_lebesgue_measure R N).
Local Notation hH := (@hausdorff_measure_is_measure R IX N).
Local Notation V := (exterior_power X N).
Local Notation vector_mass := (@current_vector_mass R h2 N N).
Local Notation hMass := (@current_vector_mass_real_norm R h2 N N).
Local Notation c := (@coordinate_basis R N).
Local Notation hc := (@coordinate_basisP R N).
Local Notation sign := ((-1 : R) ^+ n).
Local Notation top := (e_lambda c (ord_tuple N)).
Local Notation orient := (sign *: top).
Local Notation D := (@current_test_space R h2 N setT hU N).
Local Notation tv := (@current_test_value R h2 N setT hU N).
Local Notation cv := (@current_value R h2 N setT hU N).

(** Source for [subgraph_height_top_hausdorff_lebesgue]: the full
    top-dimensional ambient measure used in the characteristic
    slice of Federer 4.5.9(12), p. 489, is Lebesgue by 2.10.35. *)
Local Lemma subgraph_height_top_hausdorff_lebesgue : H = Leb.
Proof.
by apply: funext=> A; exact: (@euclidean_hausdorff_spherical_lebesgue R N A).1.
Qed.

(** Source for [subgraph_height_top_orientation_norm]: the signed
    coordinate orientation in Federer 4.5.9(12), p. 489, has mass one
    by 1.8.1, p. 38. *)
Local Lemma subgraph_height_top_orientation_norm : vector_mass orient = 1.
Proof.
rewrite (real_seminorm_scale hMass.1) euclidean_top_current_vector_mass_one.
by rewrite normrX normrN normr1 expr1n mul1r.
Qed.

(** Source for [subgraph_height_top_orientation_simple]: the signed
    ambient orientation in Federer 4.5.9(12), p. 489, is a nonzero
    simple top vector by 1.6.1, pp. 23-24. *)
Local Lemma subgraph_height_top_orientation_simple :
  simple orient /\ orient != 0.
Proof.
split.
- apply: simple_scale; first by rewrite addn1.
  exact: product_simple.
- apply/eqP=> hZero.
  have hNorm := subgraph_height_top_orientation_norm.
  rewrite hZero (real_seminorm_zero hMass.1) in hNorm.
  exact: (negP (oner_neq0 R) (introT eqP (esym hNorm))).
Qed.

(** Source for [subgraph_height_top_orientation_space]: the ambient
    top vector has the entire ambient space as its associated space,
    by the basis product rule of 1.6.1, p. 24, as used with the
    top characteristic field in Federer 4.5.9(12), p. 489. *)
Lemma subgraph_height_top_orientation_space :
  [set v | FedererSimple.T orient v] = setT.
Proof.
apply/seteqP; split; first exact: subsetT.
move=> v _.
have hSign : sign != 0 by rewrite expf_neq0 // oppr_eq0 oner_eq0.
apply: (associated_scale_nonzero top hSign v).2.
apply: product_associated_span.
exists (fun i => dual_basis hc i v).
exact: basis_vector_expansion hc v.
Qed.

(** Source for [subgraph_height_top_tangent_full]: the ambient
    (n+1)-plane from 3.2.19, p. 256, is the whole ambient space when
    applied to a top-dimensional characteristic field in 4.5.9(12). *)
Local Lemma subgraph_height_top_tangent_full
    (mu : set X -> \bar R) x :
  is_m_dimensional_approximate_tangent N mu x ->
  measure_approximate_tangent_cone hNX mu N x = setT.
Proof.
move=> [P hP].
have [hSimple hNonzero] := subgraph_height_top_orientation_simple.
have [e [he _]] := @simple_is_basis_product R h2 X N orient hNonzero hSimple.
pose Q := @GrassmannSubspace R X N (FedererSimple.T orient) (ex_intro _ e he).
have hIncl v : grassmann_val P v -> grassmann_val Q v.
  move=> _; change (FedererSimple.T orient v).
  have h : [set u | FedererSimple.T orient u] v by
    rewrite subgraph_height_top_orientation_space.
  exact: h.
rewrite hP -subgraph_height_top_orientation_space.
apply/seteqP; split=> v hv.
- exact: hIncl v hv.
- exact: (@grassmann_equal_dimension_inclusion R X N P Q hIncl v).2 hv.
Qed.

Variable A : set X.
Local Notation chi := (@CharacteristicFunction.value R X A).
Local Notation hChi := (@CharacteristicFunction.laws R X A).

(** Source for [subgraph_height_top_field]: the signed top
    orientation on a characteristic piece of G, Federer 4.5.9(12),
    p. 489, viewed as the full field of 4.1.30, p. 387. *)
Definition subgraph_height_top_field (x : X) : V :=
  if pselect (A x) then orient else 0.

(** Source for [subgraph_height_top_field_locus]: the nonzero
    locus for 4.1.30 is the literal characteristic piece used
    in the application of 4.3.8 in Federer 4.5.9(12), p. 489. *)
Lemma subgraph_height_top_field_locus :
  current_rectifiable_field_locus subgraph_height_top_field = A.
Proof.
have [_ hNonzero] := subgraph_height_top_orientation_simple.
apply/seteqP; split=> x; rewrite /current_rectifiable_field_locus
  /subgraph_height_top_field /=.
- case: (pselect (A x))=> [hx|hn].
  + by move=> _.
  + by rewrite eqxx.
- case: (pselect (A x))=> [hx|hn].
  + by move=> _; exact: hNonzero.
  + move=> hx; exact: False_rect _ (hn hx).
Qed.

(** Source for [subgraph_height_top_field_rectifiable]: every
    measurable compactly bounded top-dimensional characteristic piece
    gives the rectifiable field of 4.1.30, p. 387, used in the proof
    of Federer 4.5.9(12), p. 489. Its tangent is full at almost all
    points by 3.2.19, p. 256. *)
Lemma subgraph_height_top_field_rectifiable
    (K : smooth_compact_set hNX setT) :
  measure_measurable Leb A -> A `<=` smooth_compact_carrier K ->
  @is_current_rectifiable_field R h2 N N setT K subgraph_height_top_field.
Proof.
move=> hA hAK.
have hAH : measure_measurable H A.
  by rewrite subgraph_height_top_hausdorff_lebesgue.
have hBound := @metric_bounded_subset R IX A _ hAK
  (@euclidean_smooth_compact_bounded R N setT K).
have hRect := rectifiable_hausdorff_measure_rectifiable
  (euclidean_bounded_identity_rectifiable hBound).
constructor.
- apply: (@measurable_total_cutoff R X
    (real_norm_metric_space hMass) H hH A
    (fun _ => orient) 0 hAH).
  exact: (@measurable_total_constant R X (real_norm_metric_space hMass)
    H hH orient).
- have hFin : H A \is a fin_num.
    by rewrite (ge0_fin_numE (measure_nonnegative hH A)); exact: hRect.2.
  have hEq : (fun x => vector_mass (subgraph_height_top_field x)) = chi.
    apply: funext=> x; rewrite /subgraph_height_top_field.
    case: (pselect (A x)) => hx.
    + by rewrite subgraph_height_top_orientation_norm
        (characteristic_on_set hChi hx).
    + by rewrite (real_seminorm_zero hMass.1) (characteristic_off_set hChi hx).
  exists (fine (H A)).
  rewrite hEq fineK //.
  exact: (@measure_characteristic_integral R X H hH A chi hChi hAH).
- move=> x hx.
  rewrite /subgraph_height_top_field.
  by case: pselect=> // ha; case: hx; exact: hAK x ha.
- by rewrite subgraph_height_top_field_locus.
- rewrite subgraph_height_top_field_locus.
  have hDensity := (@federer_3_2_19 R N N A hRect hAH).1.
  apply: (measure_null_subset hH _ hDensity)=> x [hx hNot].
  split; first exact: hx.
  move=> [_ hFull]; apply: hNot.
  have e : subgraph_height_top_field x = orient.
    by rewrite /subgraph_height_top_field; case: pselect.
  change (simple (subgraph_height_top_field x) /\
    measure_approximate_tangent_cone hNX (measure_restrict H A) N x =
    [set v | FedererSimple.T (subgraph_height_top_field x) v]).
  rewrite e.
  split; first exact: subgraph_height_top_orientation_simple.1.
  by rewrite subgraph_height_top_orientation_space
    (subgraph_height_top_tangent_full hFull).
Qed.

(** Source for [subgraph_height_top_characteristic_source]:
    the signed compact characteristic current and the density field
    have the same original action, by 4.1.8, p. 362, and 2.10.35,
    p. 197, in the proof of Federer 4.5.9(12), p. 489. *)
Lemma subgraph_height_top_characteristic_source
    (hA : measure_measurable Leb A) :
  @is_current_rectifiable_source R h2 N N setT hU subgraph_height_top_field
    (sign *: @subgraph_current_characteristic R h2 n A hA).
Proof.
move=> phi.
rewrite subgraph_height_top_hausdorff_lebesgue current_value_scale.
have h := @subgraph_current_characteristic_action R h2 n A hA phi.
have hInt := (@real_subset_characteristic_integral R X Leb A chi
  (fun x => pairing top (tv phi x)) _ hChi).1 h.
have hScaled := @real_total_integral_scale R X Leb
  (euclidean_lebesgue_is_measure R N) _ _ sign hInt.
apply: (measure_integral_graph_equivalent _ hScaled) => x y.
rewrite !real_total_integrand_graph /=.
have e : sign * (chi x * pairing top (tv phi x)) =
    pairing (subgraph_height_top_field x) (tv phi x).
  rewrite /subgraph_height_top_field.
  case: (pselect (A x))=> hx.
  - by rewrite (characteristic_on_set hChi hx) !mul1r
      (linZ ((@pairing_bilinear R X R^o N).1 _)).
  - by rewrite (characteristic_off_set hChi hx) mul0r mulr0
      (lin0 ((@pairing_bilinear R X R^o N).1 _)).
by rewrite e.
Qed.
End SubgraphHeightSliceField.
