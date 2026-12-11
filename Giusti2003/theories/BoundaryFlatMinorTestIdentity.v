(** Giusti (2003), section 10.2, equations (10.29) and (10.31).
    Orthogonality to a compact mixed derivative test is preserved
    at the flat face. Use Federer's compact gradient minor identity
    before passing to the weak gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanRankOneOperatorPairing FiniteCoordinates CoordinateProjection EuclideanScalarCoordinateMaps
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext InnerNorm InnerMetric InnerProductUP
  HilbertFormCompactness RealMetricBackground RealNormUP NormMetric Hom
  NormDifferentialUP NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations NormRegularityLinearMaps ProductInnerDifferential
  NormOpenDomainLaws NormDirectionalClassLoss CurrentMapDifferential
  EllipticSystemForms EllipticSymbolOperator EllipticTestExtension EllipticCompactMinor EllipticMixedDirectionals
  SmoothCompactSet MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity RealSubsetIntegralGraph SummableRealFunctionUP
  MeasureIntegralGraphEquivalence Bilinear.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFlatMinorTestIdentity.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation e := (@coordinate_basis R m).
Local Notation d := (@coordinate_basis R k).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation cube := (@giusti_10_20_full_cube R n).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation I W g b := (is_measure_integral (measure_restrict Leb W) (real_total_integrand g) b%:E).
Local Notation C1 f D := (is_norm_class_one_field NX NS setT f D).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation coord := (@euclidean_scalar_coordinate_map R k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation rank := (@euclidean_rank_one_hom R m k).

Variables (psi : X -> R^o) (P : X -> Hom X R^o).
Hypotheses (hPsi : C1 psi P) (hPsi2 : norm_class GX GS setT psi 2%N).
Variable r : R.
Hypotheses (hr : 0 < r) (hOff : forall x, ~ (cube r) x -> P x=0).

Definition giusti_10_29_flat_minor_field (i : 'I_n) (j : 'I_k) (x : X) : H :=
  (P x (e ord0))*:rank (e (lift ord0 i)) (d j)-
  (P x (e (lift ord0 i)))*:rank (e ord0) (d j).

Lemma giusti_10_29_flat_minor_pairing i j x (F : H) :
  dot (giusti_10_29_flat_minor_field i j x) F =
  F (e (lift ord0 i)) j*P x (e ord0)-F (e ord0) j*P x (e (lift ord0 i)).
Proof.
have coordE l : dot (rank (e l) (d j)) F = F (e l) j.
  by rewrite euclidean_rank_one_operator_pairing euclidean_inner_symmetric euclidean_inner_basis.
rewrite /giusti_10_29_flat_minor_field (bilBl (inner_bilinear hH)) !(bilZl (inner_bilinear hH)).
rewrite !coordE !scalar_scaleE.
ring.
Qed.

Theorem giusti_10_29_flat_minor_compact_test i j (theta : X -> Y) :
  is_elliptic_system_test half theta ->
  I (Q r) (fun x => dot (giusti_10_29_flat_minor_field i j x) (D theta x)) 0.
Proof.
move=> hTheta.
have [hT _] := @elliptic_test_whole_extension R m k half theta hTheta.
have [K [hK [hKH hKoff]]] := hTheta.2.
have hKN := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact NT ((fun x : X => x) @` K)) in hKN.
rewrite image_id in hKN.
pose C := @Build_smooth_compact_set R X NX GX setT K (fun _ _=>Logic.I) hKN.
pose u x := coord j (theta x).
have hCoord := @norm_class_postcompose_linear R X Y R^o NX NY NS
  GX GY GS setT theta (coord j) 1%N (euclidean_scalar_coordinate_bounded j) (hT 1%N).
have [F hF] := (@norm_class_firstP R X R^o NX NS GX GS setT u).1 hCoord.
have hFu x : F x = hom_comp (coord j) (D theta x).
  apply: (@norm_differential_unique R X R^o NX NS GX GS setT u x (F x) _).
  - exact: (@norm_class_one_differential R X R^o NX NS setT u F hF x Logic.I).
  exact: (@norm_differential_postcompose_linear R X Y R^o NX NY NS GX GY GS setT theta
    x (D theta x) (coord j) (euclidean_scalar_coordinate_bounded j)
    (@current_map_differential_actual R m k setT theta hT x Logic.I)).
have hPd x := @norm_class_one_differential R X R^o NX NS setT psi P hPsi x Logic.I.
have hReg v := @norm_directional_class_loss R X R^o NX NS GX GS psi P v 1%N hPsi2 hPd.
pose v := e (lift ord0 i).
pose w := e ord0.
have [Pv hPv] := (@norm_class_firstP R X R^o NX NS GX GS setT (fun x => P x v)).1 (hReg v).
have [Pw hPw] := (@norm_class_firstP R X R^o NX NS GX GS setT (fun x => P x w)).1 (hReg w).
have hMix x : Pv x w = Pw x v.
  exact: (@elliptic_mixed_directionals_commute R X R^o NX NS GX GS psi P hPd hPsi2 x v w
    (Pv x) (Pw x)
    (@norm_class_one_differential R X R^o NX NS setT (fun z => P z v) Pv hPv x Logic.I)
    (@norm_class_one_differential R X R^o NX NS setT (fun z => P z w) Pw hPw x Logic.I)).
have hZ x : ~ smooth_compact_carrier C x -> u x=0.
  move=> hx; rewrite /u hKoff //.
  change ((0:Y) j = 0); by rewrite ffunE.
have h := @elliptic_compact_minor_integral_zero R m C u psi F P Pv Pw v w hF hPsi hPv hPw hMix hZ.
have [hB _] := @giusti_10_7_half_cube_volume R n r hr.
apply: (@restricted_integral_zero_extension_iff R E Leb hLeb (Q r) _ _ hB).2.
apply: (@real_subset_integral_total R E Leb (Q r) _ _ _ _ _).2 h.
- move=> x _.
  by rewrite giusti_10_29_flat_minor_pairing hFu !hom_compE.
move=> x hx.
have eqQ := @giusti_10_20_full_cube_half R n r hr.
case: (pselect (half x))=> hh.
- have hHull : ~ (cube r) x by move=> hC; apply: hx; rewrite -eqQ; split.
  by rewrite (@hOff x hHull) !hom_zeroE !mulr0 subrr.
have hD0 := (@elliptic_test_restricted_gradient R m k half theta hTheta).2 x hh.
by rewrite hFu hD0 !hom_compE !hom_zeroE !linear0 !mul0r subrr.
Qed.
End BoundaryFlatMinorTestIdentity.
