(** MK2, Corollary 4.8. The weighted tilt has a finite square
    integral because its cutoff is supported inside a compact subset
    of the open varifold domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal ereal topology lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerMetric InnerNearestUP HilbertFormCompactness RealNormUP NormMetric
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology NormRegularity SmoothCompactSet
  CompactSupportFunctionUP MeasureUP MeasurableFunctionUP MeasurableGraphEquivalence MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  TotalScalarLpUP TotalScalarArithmetic ScalarNormExtendedEmbedding
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureCharacteristicIntegral
  VectorDaniellPairingMeasurability.
From Allard Require Import AllardGrassmann AllardVarifolds AllardOrthogonalProjectors
  AllardProjectionGapDecomposition AllardFiniteTangentProjector AllardFiniteMeanCurvature.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightTube HeightTiltFieldMeasurability.
From MK2 Require Import HeightCurvatureBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightTiltSquareIntegral.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation bP := (@coordinate_basisP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (real_norm_metric_space NX).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation U := (@mk2_height_tube R n m).

Lemma mk2_height_tilt_square_integral (V : set GB -> \bar R) (M G : set X) (phi : X -> R) :
  is_measure V -> @mk2_4_1_height_setup R n m M -> G `<=` U M ->
  (forall x, G x -> `|phi x|<=1) ->
  is_measure_measurable_function V (total_scalar_function (@mk2_height_tilt_field R n m M G phi)) ->
  measure_measurable V (pi @^-1` @real_function_support R E phi) ->
  V (pi @^-1` @real_function_support R E phi) \is a fin_num ->
  exists a : R, is_measure_integral V
    (real_total_integrand (fun z=>(@mk2_height_tilt_field R n m M G phi z)^+2)) a%:E.
Proof.
move=> hV hM hGU hPhi hF hS hFin.
pose F := @mk2_height_tilt_field R n m M G phi.
pose C := pi @^-1` @real_function_support R E phi.
pose chi := @CharacteristicFunction.value R GB C.
pose hChi := @CharacteristicFunction.laws R GB C.
have hC := @measure_characteristic_integral R GB V hV C chi hChi hS.
rewrite -(fineK hFin) in hC.
have hV4 := @real_total_integral_scale R GB V hV chi (fine (V C)) 4 hC.
have hMeas0 := measurable_total_scalar_product hV hF hF.
have hMeas : is_measure_measurable_function V (real_total_integrand (fun z=>F z^+2)).
  have he : (fun z=>F z^+2)=(fun z=>F z*F z) by apply: funext=> z; rewrite expr2.
  rewrite he.
  have h := @measurable_scalar_extended_embedding R GB V hV _ hMeas0.
  apply: (@measurable_function_graph_equivalent R GB _ V _ _ _ h)=> x z.
  by rewrite !real_total_integrand_graph.
suff hBounds : forall z, `|F z^+2| <= 4*chi z.
  have [a [ha _]] := real_total_dominated_integral hV hMeas hV4 hBounds.
  by exists a.
move=> z.
rewrite (ger0_norm (sqr_ge0 (F z))).
case: (pselect (C z))=> hz.
- have hCh : chi z = 1 := characteristic_on_set hChi hz.
  rewrite hCh mulr1 /F /mk2_height_tilt_field.
  case: asboolP=> hG; last by rewrite expr0n // ler0n.
  have hNear := (federer1959_nearest_point_specification (mk2_height_tube_nearest (hGU z.1 hG))).1.
  pose t := tau M (npp M z.1).
  pose s := (set_val z.2 : H).
  have hs : is_orthogonal_projector hP bP m s := projection_grassmannP z.2.
  have ht : is_orthogonal_projector hP bP m t :=
    @allard_finite_tangent_projector_rank R n m M 2%N (npp M z.1) isT hM.1
      (inner_nearest_member_law hNear).
  have hP1 a (ha : is_orthogonal_projector hP bP m a) : ON a<=1.
    apply: (@hom_operator_norm_least R X X P P hP hP n (@coordinate_basis R n) bP a 1 ler01)=> u.
    rewrite mul1r.
    exact: (@allard_projector_nonexpansion R n a (orthogonal_projector_idempotent ha)
      (orthogonal_projector_symmetric ha) u).1.
  have h0 := hom_operator_norm_nonnegative hP hP bP (s-t).
  have h2 : ON (s-t)<=2.
    apply: le_trans (hom_operator_norm_add hP hP bP s (-t)) _.
    rewrite (hom_operator_norm_opp hP hP bP t).
    exact: lerD (hP1 s hs) (hP1 t ht).
  have h4 : `|phi z.1|*ON (s-t)<=2.
    apply: le_trans (ler_wpM2r h0 (hPhi z.1 hG)) _.
    by rewrite mul1r.
  have h5 : (`|phi z.1|*ON (s-t))^+2<=(2:R)^+2.
    exact: (lerXn2r 2%N (mulr_ge0 (normr_ge0 _) h0) (ler0n R 2) h4).
  have hFour : (2:R)^+2=4.
    change ((2%:R:R)^+2=4%:R).
    by rewrite expr2 -natrM.
  by rewrite hFour in h5.
- have hCh : chi z = 0 := characteristic_off_set hChi hz.
  have hPhi0 := @real_function_zero_off_support R E phi z.1 hz.
  rewrite /F /mk2_height_tilt_field hPhi0 hCh normr0 mulr0.
  by case: asboolP=> _; rewrite ?mul0r expr0n.
Qed.
End HeightTiltSquareIntegral.
