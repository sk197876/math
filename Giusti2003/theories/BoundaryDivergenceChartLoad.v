(** Giusti (2003), section 8.5 and equation (10.57).
    The divergence data in the spherical chart have quadratic
    moments on each half-cube bounded by its volume. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  EuclideanCoordinateSplit FiniteCoordinates HilbertFormCompactness RealNormUP NormMetric Hom RealMetricBackground BorelFunctionUP EuclideanHomCompositionBound
  NormDifferentialUP CurrentMapDifferential SymmetricOperatorNorm EllipticSystemForms SymmetricForms
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasurableFunctionUP SummableRealFunctionUP PartialFunctionBasic AdmissibleDeformationRectifiableRestriction.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz
  BoundaryChartApproximation BoundaryChartEnergyIntegral BoundaryChartGradientField BoundarySquareRestriction
  BoundaryDivergenceCoefficientFlux BoundaryHalfCube BoundaryBoundedVolumeMoments BoundaryChartPatchRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryDivergenceChartLoad.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hD := (@euclidean_hom_inner_productP R m m).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation ND := (inner_norm hD).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W F := (is_measure_measurable_function (mu W) (partial_function_total (F : E -> HT))).
Local Notation sq F := (fun x => (NH (F x))^+2).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation ball := [set x : E | `|x| < r].
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation D := (@current_map_differential R m m strip chart).
Local Notation Push F := (@giusti_8_5_chart_gradient R n k r D F).
Variable K : set E.
Hypotheses (hKM : measure_measurable Leb K) (hK : forall x, K x -> `|x| < r/2)
  (hStrip : small `<=` strip).
Local Notation patch := (half `&` K).
Variable A : X -> S_m H R^o 2.
Variable B : R.
Hypotheses (hB : 0 <= B)
  (hCoef : forall x, patch x -> (op (A x) <= B%:E)%E)
  (hBorel : forall P Q0, is_borel_function (fun x : E => (elliptic_form_value (A x) P Q0 : RT))).
Local Notation flux f := (fun x => giusti_10_42_divergence_flux (A x) (Push f x)).
Local Notation C := ((m%:R*3*B)^+2*(2:R)^+n).
Theorem giusti_10_57_chart_divergence_load_cube_moment
    (f : X -> H) b vmax s :
  M ball f -> I ball (sq f) b -> 0 <= vmax -> (forall x, NH (f x) <= vmax) ->
  0 < s -> Q s `<=` patch ->
  exists q, M (Q s) (flux f) /\ I (Q s) (sq (flux f)) q /\ 0 <= q <= C*vmax^+2*s^+m.
Proof.
move=> hf hb hV hF hs hQ.
have [hP _] := @giusti_8_5_localised_patch_geometry R n r hr K hKM hK.
have [hG [a [ha _]]] := @giusti_8_5_chart_gradient_field_moment R n k r hr K hKM hK hStrip f b hf hb.
have [hA [d [hd _]]] := @giusti_10_42_divergence_flux_square_moment R m k patch A (Push f)
  hBorel B a hB hCoef hG ha.
have [hQM hQV] := @giusti_10_7_half_cube_volume R n s hs.
have [hFQ _] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb patch (Q s) hQ hQM
  (flux f) d hA hd.
have hVol : mu (Q s) setT = ((2:R)^+n*s^+m)%:E.
  rewrite /measure_restrict setIT hQV.
  congr (_%:E).
  by rewrite exprMn [s^+m]exprS; ring.
have hMax : 0 <= m%:R*3*B*vmax by rewrite !mulr_ge0 ?ler0n.
have hBound : measure_almost_everywhere (mu (Q s)) [set x | NH (flux f x) <= m%:R*3*B*vmax].
  apply: (@measure_almost_everywhere_mono R E (mu (Q s)) (hm (Q s)) (Q s) _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb (Q s)))=> x hx.
  have hxP := hQ x hx.
  have hxS := hP x hxP.
  have hD1 := @current_map_differential_actual R m m strip chart
    (@giusti_8_5_ball_boundary_chart_regular R n r hr) x (@hStrip x hxS).
  have hD2 := @giusti_8_5_spherical_differential_hilbert_norm R n r x (D x) hr hxS hD1.
  have hComp := @euclidean_composition_hilbert_bound R m m k (f (chart x)) (D x).
  have hP0 : NH (Push f x) <= m%:R*3*vmax.
    apply: le_trans hComp _.
    have hC0 := @sqrtr_ge0 R (m%:R : R).
    have hD3 : 0 <= Num.sqrt (m%:R : R)*3 := mulr_ge0 hC0 (ler0n R 3).
    have hUp := le_trans
      (@ler_wpM2l R _ (inner_norm_nonnegative hH (f (chart x))) _ _ hD2)
      (@ler_wpM2r R _ hD3 _ _ (hF (chart x))).
    apply: le_trans (@ler_wpM2l R _ hC0 _ _ hUp) _.
    have eC : (Num.sqrt (m%:R : R))*(vmax*(Num.sqrt (m%:R : R)*3)) =
        ((Num.sqrt (m%:R : R))^+2)*3*vmax by ring.
    by rewrite eC sqr_sqrtr ?ler0n.
  have hD0 := @giusti_10_42_divergence_flux_bound R m k (A x) (Push f x) B hB (@hCoef x hxP).
  apply: le_trans hD0 _.
  have e0 : m%:R*3*B*vmax=B*(m%:R*3*vmax) by ring.
  rewrite e0; exact: (@ler_wpM2l R B hB _ _ hP0).
have hVol0 := mulr_ge0 (exprn_ge0 _ (ler0n R 2)) (exprn_ge0 _ (ltW hs)).
have [q [hq /andP[hq0 hQB]]] := @giusti_10_63_bounded_volume_square_moment R E H dotH hH
  (mu (Q s)) (hm (Q s)) _ _ (flux f) hMax hVol hFQ hBound.
exists q; split=> //; split=> //.
apply/andP; split=> //.
have eC : (m%:R*3*B*vmax)^+2*((2:R)^+n*s^+m)=C*vmax^+2*s^+m by ring.
by rewrite -eC.
Qed.
End BoundaryDivergenceChartLoad.
