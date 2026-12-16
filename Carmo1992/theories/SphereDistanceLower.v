(** do Carmo, Chapter 7, 2.8 specialised to the comparison for
    great-circle arcs from Chapter 3, 2.11. Every sphere curve
    has length at least its endpoints' central angle. *)
From mathcomp Require Import all_boot all_order all_algebra boolp lra ring
  classical_sets reals constructive_ereal topology.
From Federer Require Import TensorUP Hom LinearBasis GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric UnitSphereSpace InnerNormalization RealMetricBackground
  ExtendedRealOrderTopology ExtendedRealBounds LipschitzUP LipschitzIntervalRetraction
  StieltjesSubstitution CurveVariationUP CurveArcLength MetricCurveLocalization
  LipschitzCurveVariation UniformVariationPartitions
  PositiveSymmetricNormFactor FrozenTensorCurveLength
  RiemannianCurveCost RiemannianCurveRetraction RiemannianConstantTensor
  RiemannianDistanceUP RiemannianDistance.
From Carmo1992 Require Import SphereAngles SphereChordComparison.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereDistanceLower.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation EM := (inner_metric_space hP).
Local Notation RM := (real_line_metric R).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation Sph := (@euclidean_unit_sphere_set R n).
Local Notation ang := (@carmo_sphere_angle R n).
Local Notation g := (fun _ : E => B).

(** Source for [carmo_euclidean_cost_variation]: use the exact
    frozen-tensor comparison of Federer 3.2.46 for the Euclidean
    tensor in the unit-sphere length calculation. Its positive
    norm factor fixes all the axes of its orthonormal basis. *)
Lemma carmo_euclidean_cost_variation (C : RM -> EM) L a b :
  a < b -> @is_metric_lipschitz_bound R [the metricType R of RM]
    [the metricType R of EM] setT C L ->
  riemannian_curve_cost g C a b = curve_variation C a b.
Proof.
move=> hab hL.
have [J hJ] := positive_symmetric_norm_factor_exists hP.
have [f [hf [hOr hAct]]] := positive_norm_factor_axes hJ.
have hEqBasis i : J (f i) = (linear_id E) (f i).
  have [_ hE] := hAct i.
  rewrite hE (orthonormal_norm1 hP hOr i) scale1r.
  by [].
have hEq := basis_linear_ext hf J (linear_id E) hEqBasis.
have hF : (fun t => (J (C t) : EM)) = C.
  apply: funext=> t; exact (hEq (C t)).
by rewrite (@frozen_tensor_curve_cost_variation R n B hP J C L a b hJ hL hab) hF.
Qed.

(** Source for [carmo_spherical_angle_lower_variation]: the
    shorter-arc angle is at most the length of any Lipschitz
    competitor. Use a sufficiently fine partition and let the
    local angle-to-chord comparison constant approach one. *)
Lemma carmo_spherical_angle_lower_variation (C : RM -> EM) L a b :
  a <= b -> 0 < L -> (forall t, Sph (C t)) ->
  @is_metric_lipschitz_bound R [the metricType R of RM] [the metricType R of EM] setT C L ->
  ((ang (C a) (C b))%:E <= curve_variation C a b)%E.
Proof.
move=> hab hL hImage hLip.
have hBound t u : mdist (C t) (C u)<=L * `|t-u| := hLip.2 t u I I.
have hLoc := @lipschitz_curve_locally_finite_variation R [the metricType R of EM] C L hBound.
have hFin := curve_variation_fin_num hLoc hab.
pose r := fine (curve_variation C a b).
have hr : 0 <= r := fine_ge0 (curve_variation_nonnegative C hab).
rewrite -(fineK hFin) lee_fin.
change (ang (C a) (C b)<=r).
pose theta := ang (C a) (C b).
change (theta <= r).
case: (leP theta r)=> // hBad.
have ht : 0 < theta := le_lt_trans hr hBad.
have hRatio0 : 0 <= r/theta by rewrite divr_ge0 // (ltW ht).
have hRatio : r/theta < 1 by rewrite ltr_pdivrMr // mul1r.
pose k := (1+r/theta)/2.
have hk : 0 < k by rewrite /k; lra.
have hk1 : k < 1 by rewrite /k; lra.
have [d [hd hLocAngle]] := @carmo_spherical_angle_short_chord R n k hk hk1.
have hMesh0 : 0 < d/L by rewrite divr_gt0.
have [s [hPart hMesh]] := @fine_variation_partition_exists R a b (d/L) hab hMesh0.
have hStep t u : t <= u -> u-t < d/L -> k*ang (C t) (C u) <= mdist (C t) (C u).
  move=> htu hStepSmall.
  apply (hLocAngle (C t) (C u) (hImage t) (hImage u)).
  apply: le_lt_trans (hBound t u) _.
  by rewrite distrC ger0_norm ?subr_ge0 // mulrC -ltr_pdivlMr.
have [hSorted [hSize [hHead hLast]]] := hPart.
have hNonempty : s <> [::] by move=> he; rewrite he in hSize.
have hLower := @carmo_spherical_chain_bound R n C k (d/L) (ltW hk) hImage hStep
  s hNonempty hSorted hMesh a.
rewrite hHead hLast in hLower.
have hSum : ((chain_sum C s)%:E <= curve_variation C a b)%E.
  apply: extended_real_sup_upper; by exists s.
have hCut : chain_sum C s <= r by move: hSum; rewrite -(fineK hFin) lee_fin.
have hKtheta : k*theta = (theta+r)/2.
  rewrite /k; field; by rewrite (gt_eqF ht).
change (is_true (k*theta <= chain_sum C s)) in hLower.
rewrite hKtheta in hLower.
clear -hLower hCut hBad; lra.
Qed.

(** Source for [carmo_spherical_distance_lower]: the lower
    comparison for the unit-sphere case of Chapter 7, 2.8.
    Every original admissible curve costs at least the central angle. *)
Theorem carmo_spherical_distance_lower (x y : EM) :
  ((ang x y)%:E <= riemannian_distance Sph g x y)%E.
Proof.
apply: (riemannian_distance_greatest (riemannian_distance_laws Sph g x y)).
move=> C a b hC.
have [hab [_ [hRange [hStart hEnd]]]] := hC.
case: (ltP a b)=> hlt.
- pose D := fun t : RM => C (segment_retraction a b t).
  have [L [hL hLC]] := hC.2.1.
  have hD := @metric_curve_retraction_lipschitz R [the metricType R of EM] C a b L hab hLC.
  have hDS : forall t, Sph (D t) := metric_curve_retraction_image hab hRange.
  have hAd : is_riemannian_admissible_curve setT x y C a b.
    by split=> //; split; first exact hC.2.1; repeat split.
  have hDA : D a=x := (riemannian_retracted_curve_admissible hC).2.2.2.1.
  have hDB : D b=y := (riemannian_retracted_curve_admissible hC).2.2.2.2.
  have h := @carmo_spherical_angle_lower_variation D L a b hab hL hDS hD.
  rewrite hDA hDB in h.
  rewrite (@riemannian_retracted_curve_cost R n setT g (riemannian_constant_tensor hP)
    x y C a b hAd).
  change (((ang x y)%:E <= riemannian_curve_cost g D a b)%E).
  by rewrite (carmo_euclidean_cost_variation hlt hD).
- have he : a=b by apply/eqP; rewrite eq_le hab hlt.
  subst b.
  have hx : Sph x by rewrite -hStart; apply: hRange; rewrite lexx.
  have hxy : x=y by rewrite -hStart -hEnd.
  rewrite -hxy (carmo_sphere_angle_diagonal hx).
  exact: riemannian_curve_cost_nonnegative.
Qed.
End SphereDistanceLower.
