(** Federer (1969), 4.5.6(1),(3), pp. 478–479. The original
    characteristic boundary has unit density on its exterior
    normal set, and the rest has a zero-density phase at
    Hausdorff almost every point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric
  InnerOwnNormTopology HilbertFormCompactness ExteriorGrading ExteriorNorm
  SimpleElementary
  AssociatedSubspace ModuleQuotient MeasureUP MeasureBasic MeasureRestriction
  MeasureDensity
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP
  MeasureApproximateTangentUP
  MetricDensities HausdorffMeasure EuclideanLebesgueDimensions
  EuclideanFullDomainMeasure
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentAmbientVariation
  CurrentOrientationSealed CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws
  EuclideanCharacteristicCurrent EuclideanCharacteristicRestriction
  NormalCurrentsUP
  IntegralCurrentClassesUP CurrentTangentStatement CurrentTangentTheorem
  CurrentTangentLocallyRectifiableDensity GaussGreenExteriorNormal
  GaussGreenCharacteristicLocalRectifiability
  GaussGreenLocallyRectifiableOrientation
  GaussGreenZeroTangentOrientation GaussGreenTangentPointNormal
  GaussGreenCharacteristicCarrier.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenCharacteristicTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation X n := (R_n R n).
Local Notation I n := (@euclidean_inner_productP R n).
Local Notation NX n := (inner_norm (I n)).
Local Notation hNX n := (inner_norm_real_norm (I n)).
Local Notation XT n := (real_norm_metric_space (hNX n)).
Local Notation IT n := (inner_metric_space (I n)).
Local Notation F n := (@setT (X n)).
Local Notation hF n := (fun (x : X n) (_ : True) => @norm_full_domain_interior R
  (X n) (NX n) x).
Local Notation C n m := (@current_space R h2 n (F n) (hF n) m).
Local Notation V n m := (exterior_power (X n) m).
Local Notation H n m := (@hausdorff_measure R (IT n) m).
Local Notation hH n m := (@hausdorff_measure_is_measure R (IT n) m).
Local Notation Rep n m := (@is_integration_representable_current R h2 n m (F n)
  (hF n)).
Local Notation O n m T hT := (@CurrentOrientation.value R h2 n m (F n) (hF n) T
  hT).
Local Notation G n m T hT := (@CurrentOpenAmbientVariation.value R h2 n m (F n)
  (hF n) T hT).
Local Notation E n m mu := [set x : XT n |
  Order.lt 0%E (@upper_metric_density R (XT n) m mu x)].
Local Notation pt n x := (@euclidean_full_domain_point R n x).
Local Notation on_iff n m A P :=
  (@measure_almost_everywhere_on_implication R (IT n) (H n m) A P).

(** Source for [gauss_green_tangent_orientation_all_degrees]:
    The unit orientation determines the approximate tangent at
    almost every point of positive upper density, including degree
    zero. This is used in Federer 4.5.6(1), p. 479. *)
Local Lemma gauss_green_tangent_orientation_all_degrees n m (T : C n m) (hT :
  Rep n m T) :
  @is_locally_rectifiable_current R h2 n (F n) (hF n) m T ->
  measure_almost_everywhere_on (H n m) (E n m (G n m T hT))
    [set x : XT n | forall v : V n m, partial_function_graph (O n m T hT) (pt n
      x) v ->
      [ /\ (simple v \/ m = 0%N), exterior_norm h2 (I n) v = 1 &
        measure_approximate_tangent_cone (hNX n) (G n m T hT) m x =
          [set z | FedererSimple.T v z] ]].
Proof.
case: m T hT => [|m] T hT hTR.
- apply: (measure_null_subset (hH n 0%N) _ (measure_empty (hH n 0%N))).
  move=> x [hx hNot]; exfalso; apply: hNot=> v hv.
  have [hUnit hCone] := @gauss_green_zero_tangent_orientation R h2 n T hT x v
    hTR hx hv.
  by split=> //; right.
have h := @gauss_green_local_tangent_orientation R h2 n m.+1 (ltn0Sn m) T hT
  hTR.
apply: (on_iff n m.+1 _ _).2.
apply: (@measure_almost_everywhere_mono R (IT n) (H n m.+1) (hH n m.+1)
  _ _ _ ((on_iff n m.+1 _ _).1 h)).
move=> x hx hE v hv; have [hSimple hUnit hCone] := hx hE v hv.
by split=> //; left.
Qed.

Variables (j : nat).
Local Notation n := (j.+1).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Variable (A : set (X n)) (hA : measure_measurable Leb A).
Local Notation S := (@euclidean_characteristic_current R h2 n A hA).
Local Notation T := (@current_boundary R h2 n j (F n) (hF n) S).
Hypothesis hT : Rep n j T.
Local Notation mu := (@current_ambient_variation R h2 n j T hT).
Local Notation B := [set x : IT n | exists u : X n,
  @is_gauss_green_exterior_normal R n A x u].

(** Source for [federer_4_5_6_1_3]: the variation formula and
    the two zero-density conclusions of Federer 4.5.6(1),(3),
    p. 479, for the original characteristic boundary and
    actual exterior normals from 4.5.5. *)
Theorem federer_4_5_6_1_3 :
  mu = measure_restrict (H n j) B /\
  measure_almost_everywhere_on (H n j) (~` B) [set x : IT n |
    partial_function_graph (@metric_density R (XT n) j mu) x 0%E /\
    (partial_function_graph (@metric_density R (IT n) n (measure_restrict Leb
      A)) x 0%E \/
     partial_function_graph (@metric_density R (IT n) n (measure_restrict Leb
       (~` A))) x 0%E)].
Proof.
have hLocal := @gauss_green_characteristic_boundary_locally_rectifiable R h2 j A
  hA hT.
have hNS : @is_locally_normal_current R h2 n (F n) (hF n) n S.
  by split; [exact: euclidean_characteristic_current_representable|].
have eMu : G n j T hT = mu by rewrite current_open_ambient_variation_actual.
have hDensity := @current_tangent_locally_rectifiable_density_all R h2 n j T hT
  hLocal.
have hTangent := @federer_4_3_17_1 R h2 n j T hT hLocal.
have hShape := @gauss_green_tangent_orientation_all_degrees n j T hT hLocal.
rewrite /current_has_original_tangent_limit_almost in hTangent.
have hBoth := @measure_almost_everywhere_and R (IT n) (H n j) (hH n j) _ _
  ((on_iff n j _ _).1 hTangent) ((on_iff n j _ _).1 hShape).
have hClass : measure_almost_everywhere_on (H n j) (E n j (G n j T hT))
    [set x : IT n | partial_function_graph (@metric_density R (XT n) j (G n j T
      hT)) x 1%E
      /\ B x].
  apply: (on_iff n j _ _).2.
  apply: (@measure_almost_everywhere_mono R (IT n) (H n j) (hH n j) _ _ _
    hBoth).
  move=> x [hTan hGeometry] hE.
  have [d [v [P [hd [hD [hv [hAction hLimit]]]]]]] := hTan hE.
  have [hSimple hUnit hCone] := hGeometry hE v hv.
  rewrite hCone in hAction.
  rewrite eMu in hD *.
  have eN : hNS.2 = hT by exact: Prop_irrelevance.
  have h := @gauss_green_tangent_point_normal R h2 j A hA hNS x d v P
    hd (ltac:(by rewrite eN)) hSimple hUnit hAction hLimit.
  by rewrite eN in h.
rewrite eMu in hDensity hClass.
have eH : @hausdorff_measure R (XT n) j = H n j.
  apply: funext=> V0; exact: (@inner_own_norm_hausdorff R (X n) _ (I n) j V0).
rewrite -eH in hDensity hClass *.
exact: (@gauss_green_characteristic_carrier_from_tangents R h2 j A hA hT
  hDensity hClass).
Qed.
End GaussGreenCharacteristicTheorem.
