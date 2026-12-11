(** Giusti (2003), section 10.2, equation (10.25).
    The compactly localized affine map has trace zero, by
    the two quadratic limits.  Its signed equation on the
    comparison cube is the equation of the affine map. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom HomSpaceNormTopology FiniteNormMetricPolish VectorDaniellHypotheses
  NormDifferentialUP NormDifferentialSubtraction CurrentMapDifferential
  NormRegularity NormRegularityOperations EllipticSystemForms EllipticTestExtension EllipticL2SquaredIntegral
  SymmetricForms Bilinear MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  ExtendedRealOrderLimit SummableRealFunctionUP SummableRealArithmetic
  MeasurableFunctionUP PartialFunctionBasic.
From Giusti2003 Require Import BoundaryTangentialDerivativeIteration BoundaryHalfCube
  BoundaryHalfCubeCutoff BoundaryChartZeroTraceTest BoundaryRoundPatchMeasure BoundarySquareRestriction
  BoundarySmoothTestMoments BoundaryActualTraceErrors.
From Giusti2003 Require Import BoundaryNormalAffineTests BoundaryAffineHomogeneousEquation
  BoundaryCompactErrorLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalAffineTrace.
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
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation MY f a := (M YT f /\ I (fun x => (NY (f x))^+2) a).
Local Notation MH f a := (M HT f /\ I (fun x => (NH (f x))^+2) a).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Variable A : S_m H R^o 2.
Variables (a r : R).
Hypothesis hr : 0 < r.
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation TD := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (a^+j*r)) 0%N).

Theorem giusti_10_25_normal_affine_trace (xi : Y) :
  exists v : X -> Y, TD v (D v) /\
  forall x, Q r x -> v x=x ord0*:xi /\ D v x= @giusti_10_25_normal_affine_gradient R n k xi.
Proof.
have [v [v_j [K [C0 [C1 [hV [hVj [hK [hQ [hOff [hB hLim]]]]]]]]]]] :=
  @giusti_10_25_normal_affine_tests R n k xi r hr.
exists v; split; last exact: hQ.
have eQ : half `&` @giusti_10_20_full_cube R n (a^+0*r) = Q r.
  by rewrite expr0 mul1r; exact: giusti_10_20_full_cube_half hr.
have hQH : Q r `<=` half by rewrite -eQ; move=> x hx; exact: hx.1.
split.
- rewrite eQ; move=> theta hTheta.
  have hGlob := (@elliptic_test_whole_extension R m k (Q r) theta hTheta).1.
  have hTest : is_elliptic_system_test half theta.
    split.
    + move=> j; exact: (@norm_class_open_restriction R X Y NX NY GX GY setT half theta j
        (fun _ _ => Logic.I) (@giusti_8_5_flat_half_space_interior R n) (hGlob j)).
    have [S [hS [hS0 hSOff]]] := hTheta.2.
    by exists S; split=> //; split; first exact: subset_trans hS0 hQH.
  have h := @giusti_10_25_constant_differential_equation R n k A
    (@giusti_10_25_normal_affine_gradient R n k xi) theta hTest.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  rewrite !real_total_integrand_graph.
  case: (pselect (Q r x))=> hx; first by rewrite (hQ x hx).2.
  have h0 := (@elliptic_test_restricted_gradient R m k (Q r) theta hTheta).2 x hx.
  by rewrite h0 !(bil0r (elliptic_form_symmetric_bilinear A).1).
have [[g0 [hMV hIV]] [g1 [hMD hID]]] := @giusti_10_3_smooth_test_quadratic_moments R m k setT v hV.
have hHalfMeas := @giusti_10_3_half_space_measurable R n.
have [hMV0 [s0 [hs0 _]]] := @giusti_10_3_square_moment_restrict R E Y _ hY Leb hLeb setT half
  (fun _ _ => Logic.I) hHalfMeas v g0 hMV hIV.
have [hMD0 [s1 [hs1 _]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb setT half
  (fun _ _ => Logic.I) hHalfMeas (D v) g1 hMD hID.
have hSepY := @finite_norm_metric_separable R Y NY GY k (@coordinate_basis R k) (@coordinate_basisP R k).
have hSepH : is_separable_normed_space GH.
  have [l [basis hBasis]] := @hom_space_finite_basis R X Y m (@coordinate_basis R m) (@coordinate_basisP R m)
    k (@coordinate_basis R k) (@coordinate_basisP R k).
  exact (@finite_norm_metric_separable R H NH GH l basis hBasis).
pose eV j x := v_j j x-v x.
pose eD j x := D (v_j j) x-D v x.
have hMeas j := @giusti_10_5_smooth_trace_errors_measurable R m k half v (D v) (v_j j)
  hSepY hSepH (hVj j) hMV0 hMD0.
have hVMeas j := (@elliptic_total_l2_squared_integral R E mu Y _ hY (eV j) hm (hMeas j).1).1.
have hDMeas j := (@elliptic_total_l2_squared_integral R E mu H _ hH (eD j) hm (hMeas j).2).1.
have hVB j x : K x -> `|(NY (eV j x))^+2| <= C0^+2.
  move=> hx; rewrite ger0_norm ?sqr_ge0 //.
  have h := (hB j x hx).1.
  have hN := inner_norm_nonnegative hY (eV j x).
  by rewrite (ler_sqr hN (le_trans hN h)).
have hDB j x : K x -> `|(NH (eD j x))^+2| <= C1^+2.
  move=> hx; rewrite ger0_norm ?sqr_ge0 //.
  have h := (hB j x hx).2.
  have hN := inner_norm_nonnegative hH (eD j x).
  by rewrite (ler_sqr hN (le_trans hN h)).
have hVOff j x (hx : ~ K x) : (NY (eV j x))^+2 = 0 by rewrite /eV (hOff j x hx).1 inner_norm0 expr0n.
have hDOff j x (hx : ~ K x) : (NH (eD j x))^+2 = 0 by rewrite /eD (hOff j x hx).2 inner_norm0 expr0n.
have hVLim x (hx : half x) : exists J, forall j, (J<=j)%N -> (NY (eV j x))^+2 = 0.
  have [i hi] := hLim x hx.
  by exists i=> j hj; rewrite /eV (hi j hj).1 subrr inner_norm0 expr0n.
have hDLim x (hx : half x) : exists J, forall j, (J<=j)%N -> (NH (eD j x))^+2 = 0.
  have [i hi] := hLim x hx.
  by exists i=> j hj; rewrite /eD (hi j hj).2 subrr inner_norm0 expr0n.
have [a_j [ha_j hLa]] := @giusti_10_25_compactly_dominated_error_limit R n K (C0^+2)
  (fun j x => (NY (eV j x))^+2) hK hVMeas hVB hVOff hVLim.
have [b_j [hb_j hLb]] := @giusti_10_25_compactly_dominated_error_limit R n K (C1^+2)
  (fun j x => (NH (eD j x))^+2) hK hDMeas hDB hDOff hDLim.
exists v_j,s0,s1,a_j,b_j; split; first by split.
split; first by split.
split=> //; split; first by move=> j; exact: (conj (hMeas j).1 (ha_j j)).
split; first by move=> j; exact: (conj (hMeas j).2 (hb_j j)).
by split.
Qed.
End BoundaryNormalAffineTrace.
