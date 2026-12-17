(** Federer (1969), 4.3.14, pp. 452–454. The rectifiable cone
    and the two reconstruction formulas, with the original
    scalar Lebesgue integral in the time variable. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity InnerNorm
  HilbertFormCompactness RealMetricBackground EuclideanOneCoordinate EuclideanRadialDifferential
  EuclideanLebesgueDimensions ScalarAffineLebesgue LebesgueScalarMeasure
  CurrentSpaces CurrentDegreeTransport CurrentDilation CurrentCompactPushforwardAlgebra
  CurrentFiniteMassRepresentation IntegralCurrentClassesUP IntegralCurrentUnionInclusions IntegralCurrentLocalClasses
  MapSliceLocalFlat MeasureUP MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurePushforward PushforwardIntegral PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  SummableRealFunctionUP RealSubsetIntegralGraph
  CurrentOrientedCone CurrentConeRadialSmooth CurrentConeRadialProduct CurrentConeRadialReconstruction
  CurrentConeRadialRectifiableCaps CurrentConeRadialPosition CurrentConeRadialWeightedIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Federer (1969), 2.6.5, pp. 119–120, identifies the scalar and
    one-coordinate Lebesgue measures. The pushforward integral of
    2.4.18, p. 90, transfers the positive time integral in 4.3.14,
    p. 453. *)
Local Lemma current_cone_scalar_ray_integral (R : realType) (f : R -> R) v :
  let t := @euclidean_one_project R in
  is_measure_subset_integral (@euclidean_lebesgue_measure R 1) [set y | 0 < t y]
    (real_total_integrand (fun y=>f (t y))) v ->
  is_measure_subset_integral (@lebesgue_scalar_measure R) [set r : R | 0<r]
    (real_total_integrand f) v.
Proof.
pose Y := (R_n R 1).
pose X := real_line_metric R.
pose E := @euclidean_one_embed R.
pose t := @euclidean_one_project R.
pose mu := @euclidean_lebesgue_measure R 1.
pose hm := euclidean_lebesgue_is_measure R 1.
pose P := [set r : R | 0<r].
pose F r := if pselect (P r) then f r else 0.
have hOn r : P r -> F r = f r by rewrite /F; case: pselect.
have hOff r : ~P r -> F r = 0 by rewrite /F; case: pselect.
move=> coordinate hi.
have hI := (@real_subset_integral_total R Y mu (t @^-1` P)
  (fun y=>f (t y)) (fun y=>F (t y)) v
  (fun y h=>hOn (t y) h) (fun y h=>hOff (t y) h)).1 hi.
have ee : @measure_pushforward R Y X t mu = @lebesgue_scalar_measure R.
  apply: funext=> C.
  rewrite /measure_pushforward -scalar_lebesgue_embedding_volume.
  congr (mu _); apply/seteqP; split=> y.
  - move=> hy; exists (t y); first exact hy.
    exact: euclidean_one_projectK.
  move=> [r hr <-].
  change (C (t (E r))).
  by rewrite /t /E euclidean_one_embedK.
have hG : forall y z, partial_function_graph (real_total_integrand (fun y : Y=>F (t y))) y z <->
    partial_function_graph (partial_function_precompose t (real_total_integrand F)) y z.
  move=> y z.
  change (partial_function_graph (real_total_integrand (fun y : Y=>F (t y))) y z <->
    partial_function_graph (real_total_integrand F) (t y) z).
  by rewrite !real_total_integrand_graph.
have hPre := @measure_integral_graph_equivalent R Y mu _ _ v hG hI.
have hPush := (@measure_pushforward_integral_iff R Y X mu hm t (real_total_integrand F)
  hPre.1 v).1 hPre.
rewrite ee in hPush.
exact: (@real_subset_integral_total R X (@lebesgue_scalar_measure R) P f F v hOn hOff).2 hPush.
Qed.

Section CurrentConeRadialIntegralEndpoint.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation U := (@setT X).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior N x).
Local Notation C j := (@current_space R h2 n U hU j).
Local Notation cv j := (@current_value R h2 n U hU j).
Local Notation DT j := (@current_test_space R h2 n U hU j).
Local Notation spt j := (@current_support R h2 n U hU j).
Local Notation m := (k+1)%N.
Local Notation d := (1+k)%N.
Local Notation LRect j := (@is_locally_rectifiable_current R h2 n U hU j).
Local Notation Rect j := (@is_rectifiable_current R h2 n U hU j).
Local Notation f := (@euclidean_radial_norm R n).
Local Notation E := (@euclidean_one_embed R).
Local Notation hf := (@current_cone_radial_lipschitz R n).
Local Notation S := [set x : XT | N x = 1].
Local Notation Wedge := (@current_cone_position_product R h2 n k).
Local Notation Tr := (@current_degree_transport R h2 n U hU m d (addnC k 1)).
Local Notation At T hT y A := (@is_map_slice_local_at R h2 n 1 k U hU f hf T hT y A).
Local Notation Dil Q hQc t := (@current_compact_map_pushforward R h2 n n U U hU hU
  (@current_dilation_map R n t) (@current_dilation_image R n t) (@current_dilation_smooth R n t) d Q hQc).

(** Federer (1969), 4.3.14, pp. 452–454. The locally
    rectifiable hypothesis alone supplies the original locally
    flat input for the pointwise slicing predicate. Both current
    reconstructions use that predicate's unit slice. *)
Theorem federer_4_3_14_rectifiable_cone (T : C m) (hRect : LRect m T) :
  is_oriented_current_cone T ->
  let hT := locally_integral_flat_current_is_locally_flat
     (locally_rectifiable_current_is_integral_flat hRect) in
  exists Q : C k, exists hQ : spt k Q `<=` S,
  exists hW : @compact XT (spt d (Wedge Q)),
    [/\ Rect k Q, At T hT (E 1) Q,
      (forall r (hr : 0<r), Rect k (@current_dilation R h2 n k r hr Q) /\
        At T hT (E r) (@current_dilation R h2 n k r hr Q)),
      Tr T = @current_cone_radial_product R h2 n k Q hQ &
      forall phi : DT d,
        is_measure_subset_integral (@lebesgue_scalar_measure R) [set r : R | 0<r]
          (real_total_integrand (fun r => ((-1)^+k/r) * cv d (Dil (Wedge Q) hW r) phi))
          (cv d (Tr T) phi)%:E].
Proof.
move=> hC hT.
have [Q [hQ [hRectQ hS hSlices hCurrent]]] :=
  @federer_4_3_14_radial_slices_and_reconstruction R h2 n k T hRect hT hC.
have hQc := @current_cone_radial_sphere_support_compact R h2 n k Q hQ.
exists Q,hQ,(@current_cone_radial_position_product_compact R h2 n k Q hQc); split=> // phi.
rewrite hCurrent.
apply: current_cone_scalar_ray_integral.
have hRepQ := current_finite_mass_representation (rectifiable_current_is_flat_finite_mass hRectQ).2.
exact: (@current_cone_radial_product_weighted_integral R h2 n k Q hQ hQc hRepQ phi).
Qed.
End CurrentConeRadialIntegralEndpoint.
