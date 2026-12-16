(** MK2, Corollary 4.8. The square of the height integrates
    against the weight measure, the projection of the varifold. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerMetric InnerNearestUP RealNormUP NormMetric ExtendedRealOrderTopology
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence PartialFunctionUP
  MeasurableFunctionUP MeasurableGraphEquivalence PartialFunctionBasic SummableRealFunctionUP PushforwardTotalNonnegativeIntegral
  TotalScalarLpUP TotalScalarArithmetic ScalarNormExtendedEmbedding.
From Federer1959 Require Import ReachDefinition.
From Allard Require Import AllardGrassmann AllardVarifolds.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestClass HeightTube HeightTiltFieldMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightDistanceWeightIntegral.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation EM := (inner_metric_space hP).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation U := (@mk2_height_tube R n m).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation alpha := (@mk2_height_normal_displacement R n).
Local Notation dist := (@federer1959_distance R n).
Local Notation height := (@mk2_height_distance_field R n).

Lemma mk2_height_distance_field_value (M G : set X) :
  G `<=` U M ->
  forall x, height M G x = if `[<G x>] then fine (dist M x) else 0.
Proof.
move=> hGU x; rewrite /mk2_height_distance_field.
case: asboolP=> hx //.
have hNear := (federer1959_nearest_point_specification (mk2_height_tube_nearest (hGU x hx))).1.
have hDist := (@federer1959_distance_nearest R n M x (npp M x)
  (inner_nearest_member_law hNear)).2 hNear.
by rewrite hDist.
Qed.

Lemma mk2_height_distance_weight_integral (V : set GB -> \bar R) (M G : set X) :
  is_measure V ->
  is_measure_measurable_function V (total_scalar_function (fun z=>height M G z.1)) ->
  exists a : \bar R,
    is_measure_integral V (real_total_integrand (fun z=>(height M G z.1)^+2)) a /\
    is_measure_integral (varifold_weight V) (real_total_integrand (fun x=>(height M G x)^+2)) a.
Proof.
move=> hV hF.
pose f (x : EM) : extended_real_line R := ((height M G x)^+2)%:E.
have hMeas0 := measurable_total_scalar_product hV hF hF.
have hMeas : is_measure_measurable_function V (partial_function_total (fun z=>f (pi z))).
  have he : (fun z : GB=>f (pi z))=(fun z=>( (height M G z.1*height M G z.1)%:E : extended_real_line R)) by
    apply: funext=> z; rewrite /f expr2.
  rewrite he.
  have h0 := @measurable_scalar_extended_embedding R GB V hV _ hMeas0.
  apply: (@measurable_function_graph_equivalent R GB (extended_real_line R) V _ _ _ h0)=> z a.
  change ((exists y : R^o, height M G z.1*height M G z.1=y /\ y%:E=a) <->
    (height M G z.1*height M G z.1)%:E=a).
  split.
  - by move=> [y [<- <-]].
  - by move=> <-; exists (height M G z.1*height M G z.1).
have [a [hBundle hWeight]] := @pushforward_total_nonnegative_integrals R GB EM V hV pi f
  (fun x=>ltac:(by rewrite /f lee_fin sqr_ge0)) hMeas.
exists a; split.
- apply: (measure_integral_graph_equivalent _ hBundle)=> z b.
  by rewrite real_total_integrand_graph.
- apply: (measure_integral_graph_equivalent _ hWeight)=> x b.
  by rewrite real_total_integrand_graph.
Qed.
End HeightDistanceWeightIntegral.
