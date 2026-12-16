(** MK2, Remark 4.9. Compare the cutoff-weighted tilt and the
    open-cylinder height with the integrals on closed cylinders. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric NormMetricContinuity NormMetricScaleContinuity HilbertFormCompactness
  RealMetricBackground ExtendedRealOrderTopology FunctionLatticeUP PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages BorelFunctionBasic MeasureAlmostBasic
  MeasureUP RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeLowerIntegral MeasureIntegralComparison MeasureNonnegativeIntegral
  ContinuousRealIntegrandMeasurable MeasurableFunctionUP MeasurableGraphEquivalence
  MeasurableTotalPiecewise MeasurableTotalBasic SummableRealFunctionUP
  TotalScalarLpUP TotalScalarMeasurability TotalScalarArithmetic ScalarNormExtendedEmbedding RealTotalCharacteristicBounds
  HomOperatorNorm EuclideanHomOperator.
From Federer1959 Require Import ReachDefinition DistanceLipschitz NearestPointContinuity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFiniteTangentProjector.
From MK2 Require Import HeightTiltFieldMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SquareIntegralRestriction.
Variables (R : realType) (X : choiceType).
Local Notation Int := (@is_measure_integral R X).

Lemma mk2_height_square_total_measurable (V : set X -> \bar R) (f : X -> R) :
  is_measure V -> is_measure_measurable_function V (total_scalar_function f) ->
  is_measure_measurable_function V (real_total_integrand (fun x=>(f x)^+2)).
Proof.
move=> hV hf.
rewrite /total_scalar_function in hf.
have h0 := @measurable_scalar_extended_embedding R X V hV _ (@measurable_total_scalar_product R X V hV f f hf hf).
apply: (@measurable_function_graph_equivalent R X _ V _ _ _ h0)=> x y.
by rewrite !real_total_integrand_graph expr2.
Qed.

Lemma mk2_height_square_restriction (V : set X -> \bar R) (F : X -> R) (S : set X) :
  is_measure V -> measure_measurable V S ->
  is_measure_measurable_function V (real_total_integrand (fun x=>F x^+2)) ->
  exists a : \bar R,
    (0<=a)%E /\ Int V (real_total_integrand (fun x=>if `[<S x>] then F x^+2 else 0)) a.
Proof.
move=> hV hS hF.
pose F0 (x : X) : extended_real_line R := (F x^+2)%:E.
have hF0 : is_measure_measurable_function V (partial_function_total F0).
  apply: (@measurable_function_graph_equivalent R X _ V _ _ _ hF)=> x y.
  by rewrite real_total_integrand_graph.
have hP := @measurable_total_piecewise R X [the topologicalType of extended_real_line R]
  V hV S F0 (fun _=>0%E) hS hF0 (@measurable_total_constant R X [the topologicalType of extended_real_line R] V hV 0%E).
pose u x := if `[<S x>] then F x^+2 else 0.
have he : (fun x : X=>if pselect (S x) then F0 x else (0%E : extended_real_line R)) =
    (fun x : X=>(u x)%:E : extended_real_line R).
  apply: funext=> x; rewrite /u /F0.
  case: (pselect (S x))=> hX.
  - by rewrite (asboolT hX).
  - by rewrite (asboolF hX).
rewrite he in hP.
have hu : is_measure_measurable_function V (real_total_integrand u).
  apply: (@measurable_function_graph_equivalent R X _ V _ _ _ hP)=> x y.
  by rewrite real_total_integrand_graph.
have hu0 : function_nonnegative u.
  by move=> x; rewrite /u; case: asboolP=> _; [exact: sqr_ge0|exact: lexx].
have [hI hA] := nonnegative_measurable_function_integral hV hu
  (@real_total_nonnegative_almost R X V hV u hu0).
by exists (measure_lower_integral V (real_total_integrand u)).
Qed.
End SquareIntegralRestriction.

Section HeightCylinderIntegrals.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation D := (@federer1959_distance R n).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation tilt := (@mk2_height_tilt_field R n m).

Definition mk2_height_on_closed (M C : set E) (x : E) : R :=
  if `[<C x>] then (fine (D M x))^+2 else 0.

Definition mk2_tilt_on_closed (M C : set E) (z : GB) : R :=
  if `[<C (pi z)>] then ON (set_val z.2-tau M (npp M (pi z)))^+2 else 0.

Lemma mk2_height_closed_integral (V : set GB -> \bar R) (M C : set E) :
  is_varifold V -> closed M -> M !=set0 -> closed C ->
  exists a : \bar R, (0<=a)%E /\
    is_measure_integral (varifold_weight V) (real_total_integrand (mk2_height_on_closed M C)) a.
Proof.
move=> hV hM hNE hC.
have [hW hWR] := allard_3_1 hV.
have hBR := radon_borel_regular hW hWR.
have hB := borel_regular_borel_measurable hW hBR (closed_borel_set hC).
pose d x := fine (D M x).
have hd : continuous (d : E -> real_line_metric R).
  apply: (@metric_fixed_lipschitz_continuous R E (real_line_metric R) _ 1 ler01)=> u v.
  rewrite real_line_metric_distanceE mul1r.
  change (`|d u-d v|<=N (u-v)).
  exact (@federer1959_4_8_1_distance_lipschitz R n M hM hNE u v).
have hd0 : is_measure_measurable_function (varifold_weight V) (total_scalar_function d).
  apply: (@real_total_scalar_measurable R E (varifold_weight V) hW d).
  constructor.
  - rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hW.
  - move=> B hBT; rewrite partial_function_total_preimage.
    apply: (@borel_regular_borel_measurable R E (varifold_weight V) hW hBR).
    exact (@continuous_borel_function E [the topologicalType of real_line_metric R] d hd B hBT).
exact: (@mk2_height_square_restriction R E (varifold_weight V) d C hW hB
  (mk2_height_square_total_measurable hW hd0)).
Qed.

Lemma mk2_tilt_closed_integral (V : set GB -> \bar R) (M G C : set E) (phi : E -> R) :
  is_varifold V -> closed C -> C `<=` G -> (forall x, C x -> phi x = 1) ->
  is_measure_measurable_function V (total_scalar_function (tilt M G phi)) ->
  exists a : \bar R, (0<=a)%E /\
    is_measure_integral V (real_total_integrand (mk2_tilt_on_closed M C)) a.
Proof.
move=> hV hC hCG hOne hF.
have hM := varifold_measure hV.
have hBR := radon_borel_regular hM (varifold_radon hV).
have hSC : closed (pi @^-1` C).
  apply: (@preimage_closed GB E pi C)=> //.
  by move=> z _; exact: grassmann_bundle_point_continuous.
have hB := borel_regular_borel_measurable hM hBR (closed_borel_set hSC).
have hSq := mk2_height_square_total_measurable hM hF.
have he : mk2_tilt_on_closed M C = (fun z : GB=>if `[<C (pi z)>] then (tilt M G phi z)^+2 else 0).
  apply: funext=> z; rewrite /mk2_tilt_on_closed /mk2_height_tilt_field.
  case: asboolP=> hZ //.
  by rewrite (asboolT (hCG _ hZ)) (hOne _ hZ) normr1 mul1r.
rewrite he.
exact: (@mk2_height_square_restriction R GB V (tilt M G phi) (pi @^-1` C) hM hB hSq).
Qed.

Lemma mk2_tilt_closed_le_cutoff (V : set GB -> \bar R) (M G C : set E) (phi : E -> R)
    (t s : \bar R) :
  is_measure V -> C `<=` G -> (forall x, C x -> phi x = 1) ->
  is_measure_integral V (real_total_integrand (mk2_tilt_on_closed M C)) t ->
  is_measure_integral V (real_total_integrand (fun z=>(tilt M G phi z)^+2)) s ->
  (t<=s)%E.
Proof.
move=> hV hCG hPhi ht hs.
apply: (measure_integral_monotone hV ht hs).
apply: (@real_total_pointwise_order_almost R GB V hV _ _)=> z.
rewrite /mk2_tilt_on_closed; case: asboolP=> hC; last exact: sqr_ge0.
by rewrite /mk2_height_tilt_field (asboolT (hCG _ hC)) (hPhi _ hC) normr1 mul1r.
Qed.

Lemma mk2_height_open_le_closed (V : set GB -> \bar R) (M G C : set E) (t s : \bar R) :
  is_measure (varifold_weight V) -> G `<=` C ->
  is_measure_integral (varifold_weight V)
     (real_total_integrand (fun x=>(if `[<G x>] then fine (D M x) else 0)^+2)) t ->
  is_measure_integral (varifold_weight V) (real_total_integrand (mk2_height_on_closed M C)) s ->
  (0<=t<=s)%E.
Proof.
move=> hW hGC ht hs.
have hp : function_nonnegative (fun x=>(if `[<G x>] then fine (D M x) else 0)^+2).
  by move=> x; apply: sqr_ge0.
have hPos := real_total_nonnegative_almost hW hp.
have hL := measure_lower_integral_nonnegative hW hPos.
have he := measure_lower_integral_unique (measure_lower_integral_specification _ _) ht.2.2.
apply/andP; split; first by rewrite -he.
apply: (measure_integral_monotone hW ht hs).
apply: (@real_total_pointwise_order_almost R E (varifold_weight V) hW _ _)=> x.
rewrite /mk2_height_on_closed; case: asboolP=> hx.
- by rewrite (asboolT (hGC x hx)).
- by rewrite expr0n //; case: asboolP=> _; [exact: sqr_ge0|exact: lexx].
Qed.
End HeightCylinderIntegrals.
