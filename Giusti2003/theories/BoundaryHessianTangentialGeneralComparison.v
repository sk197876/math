(** Giusti (2003), (10.27) and (10.31), pp. 356–357.
    Apply the gradient estimate to the tangential derivatives
    with arbitrary constant columns in the comparison. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions cardinality classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP EllipticIntegrationByParts EllipticSymbolOperator EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralBounds MeasurableFunctionUP SummableRealFunctionUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality AdmissibleDeformationRectifiableRestriction
  FiniteBorelProductRestriction RestrictedFunctionMeasurability RadialHolderExtensionPolar PartialFunctionBasic MeasurableTotalBasic BorelFunctionBasic EllipticFrozenProductMeasurable
  EllipticFiniteTestIntegrals SummableRealArithmetic TotalScalarMeasurability TotalScalarLpUP RealMetricBackground GradientKernelConvolution HomSpaceNormTopology FiniteNormMetricPolish VectorDaniellHypotheses.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevDerivativeUniqueness.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryHalfCubeRegularity
  BoundaryTangentialDerivativeIteration BoundaryHomogeneousNormalLayers BoundaryWeakDerivativeRestriction
  BoundarySquareRestriction BoundaryActualTraceErrors DirichletGradientAssembly.
From Giusti2003 Require Import BoundaryHalfCubeGradientOscillation BoundaryNormalAffineTests
  BoundaryHessianTangentialTrace BoundaryGradientMeanComparison.

From Giusti2003 Require Import BoundaryHalfCubeGradientGeneralComparison BoundaryHessianCentredComparison.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianTangentialGeneralComparison.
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
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation QI s := (@giusti_10_7_half_cube_interior R n s).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation e := (@coordinate_basis R m).
Local Notation coord F i j := (fun x : X => F x (e i) j).
Local Notation sq F := (fun x : X => (NH (F x))^+2).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Local Notation AE W P := (measure_almost_everywhere (mu W) P).
Local Notation M W F := (@is_measure_measurable_function R E HT (mu W) (partial_function_total (F : E -> HT))).
Local Notation L W f := (total_scalar_lp (mu W) (2:R)%:E f).
Variables (A : S_m H R^o 2) (M0 c a : R).
Hypotheses (hMC : 0 < M0) (hc : 0 < c) (ha : 0 < a) (ha1 : a < 1)
  (hA : (symmetric_operator_norm GH.1 NS A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation TD s u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (a^+j*s)) 0%N u F).
Local Notation sqM W F b := (M W F /\ I W (sq F) b).
Local Notation Weak s i := (has_weak_derivative (QI s) (gt_one_coordinate_multiindex i)).
Local Notation C := (c^-1*(k%:R*((((n*k+n* m*k)%N)%:R)*M0))).
Local Notation coeff := (elliptic_coefficient A).

Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation mass s := (s*(2*s)^+n).
Local Notation Imean t F avg := (forall i j, I (Q t) (coord F i j) (avg i j*mass t)).
Local Notation nc := (m.+2).

Theorem giusti_10_27_tangential_hessian_general_comparison :
  exists C0 : R, 0 <= C0 /\
  forall r t, 0 < r -> 0 < t -> t <= r ->
  forall (u : X -> Y) (F : X -> H) (G : 'I_m -> X -> H) (b : 'I_m -> R),
    TD r u F ->
    (forall j i l, Weak r j (coord F i l) (coord (G j) i l)) ->
    (forall j, sqM (Q r) (G j) (b j)) ->
    forall (s : 'I_n) (L0 : H) b0,
    I (Q r) (sq (fun x => G (lift ord0 s) x-L0)) b0 ->
    exists avg d, Imean t (G (lift ord0 s)) avg /\
      I (Q t) (sq (fun x => G (lift ord0 s) x-build avg)) d /\
      d <= C0*(t/r)^+nc*b0.
Proof.
have [S [hS hOsc]] := @giusti_10_29_half_cube_gradient_general_comparison R n k A M0 c a
  hMC hc ha ha1 hA hRank.
have hai : 0 < a^-1 by rewrite invr_gt0.
have hAi : 0 <= (a^-1)^+nc := exprn_ge0 _ (ltW hai).
exists ((1+S)*(a^-1)^+nc); split; first exact: mulr_ge0 (addr_ge0 ler01 hS) hAi.
move=> r t hr ht htr u F G b hTrace hG hGB s L0 b0 hb0.
pose H0 := G (lift ord0 s).
pose Q0 x := H0 x-L0.
have hb : 0 <= b0.
  by move: (@total_integral_nonnegative R E (mu (Q r)) _ _ (hM (Q r))
    (fun x => sqr_ge0 (NH (Q0 x))) hb0); rewrite lee_fin.
have hSep : is_separable_normed_space GH.
  have [d0 [bs hbs]] := @hom_space_finite_basis R X Y m e (@coordinate_basisP R m)
    k (@coordinate_basis R k) (@coordinate_basisP R k).
  exact: (@finite_norm_metric_separable R H NH GH d0 bs hbs).
have [hQr eVr] := @giusti_10_7_half_cube_volume R n r hr.
have [hQt eVt] := @giusti_10_7_half_cube_volume R n t ht.
have htMass : 0 < mass t := mulr_gt0 ht (exprn_gt0 n (mulr_gt0 (ltr0n R 2) ht)).
have htE : mu (Q t) setT = (mass t)%:E by rewrite /measure_restrict setIT eVt.
have hM0 : M (Q r) Q0.
  have hC := @measurable_total_constant R E HT (mu (Q r)) (hM (Q r)) (L0).
  exact: (@giusti_10_5_actual_field_difference_measurable R E H _ hH (mu (Q r)) (hM (Q r)) hSep
    H0 (fun _ => L0) (hGB (lift ord0 s)).1 hC).
have hRestrict z (hz : 0 < z) : z <= r -> exists d, I (Q z) (sq Q0) d /\ d <= b0.
  move=> hzR.
  exact: (@giusti_10_3_square_moment_restrict R E H _ hH Leb hm (Q r) (Q z)
    (@giusti_10_7_half_cube_nested R n _ _ hzR) (@giusti_10_7_half_cube_volume R n z hz).1
      Q0 b0 hM0 hb0).2.
have hPow : 0 <= (t/r)^+nc := exprn_ge0 _ (ltW (divr_gt0 ht hr)).
case: (leP t (a*r))=> htA.
- have har := mulr_gt0 ha hr.
  have har1 : a*r <= r.
    have h := @ler_wpM2r R r (ltW hr) a 1 (ltW ha1).
    by rewrite mul1r in h.
  have [v [K [d [hV [hAgree [hD0 hD1]]]]]] := @giusti_10_26_tangential_hessian_trace R n k A M0 c a r
    hMC hc ha ha1 hr hA hRank u F G b hTrace hG hGB s.
  have [d0 [hD hDcap]] := @hRestrict (a*r) har har1.
  have hK0 : I (Q (a*r)) (sq (fun x => K x-L0)) d0.
    apply: (@measure_integral_almost_equal R E (mu (Q (a*r))) (hM (Q (a*r))) _ _ _ hD).
    apply: (@measure_almost_everywhere_mono R E (mu (Q (a*r))) (hM (Q (a*r))) _ _ _ hAgree)=> x hx.
    by exists ((NH (K x-L0))^+2)%:E; rewrite !real_total_integrand_graph hx.
  have hKglob : exists z, sqM half K z.
    destruct hV as (_ & theta & p0 & q0 & a_j & b_j & _ & hF0 & _).
    by exists q0.
  have [Kmoment hKm] := hKglob.
  have hAH : Q (a*r) `<=` half.
    rewrite -(@giusti_10_20_full_cube_half R n (a*r) har).
    by move=> x [hx _].
  have [hMK _] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hm
    half (Q (a*r)) hAH (@giusti_10_7_half_cube_volume R n (a*r) har).1 K Kmoment hKm.1 hKm.2.
  have hML := @giusti_10_39_shifted_column_measurable R E m k (mu (Q (a*r))) (hM (Q (a*r))) K L0 hMK.
  have [avg [dz [hMean [hI hB0]]]] := @hOsc (a*r) t har ht htA v K d0 hV L0 hML hK0.
  have hC := @measure_restrict_almost_everywhere R E (mu (Q (a*r))) (hM (Q (a*r))) (Q t) _ hAgree.
  rewrite (@measure_restrict_nested_subset R E Leb (Q (a*r)) (Q t)
    (@giusti_10_7_half_cube_nested R n _ _ htA)) in hC.
  have hTransfer (z : H -> R) b1 : I (Q t) (fun x => z (K x)) b1 -> I (Q t) (fun x => z (H0 x)) b1.
    move=> hZ.
    apply: (@measure_integral_almost_equal R E (mu (Q t)) (hM (Q t)) _ _ _ hZ).
    apply: (@measure_almost_everywhere_mono R E (mu (Q t)) (hM (Q t)) _ _ _ hC)=> x hx.
    by exists (z (K x))%:E; rewrite !real_total_integrand_graph hx.
  exists avg,dz; split.
  + by move=> i j; exact: (@hTransfer (fun L => L (e i) j) _ (hMean i j)).
  split.
  + apply: (@hTransfer (fun L => (NH (L-build avg))^+2)).
    apply: (measure_integral_graph_equivalent _ hI)=> x z.
    by rewrite !real_total_integrand_graph giusti_10_61_gradient_difference_square pair_bigA.
  have hC0 := @ler_wpM2l R (S*(t/(a*r))^+nc)
    (mulr_ge0 hS (exprn_ge0 _ (ltW (divr_gt0 ht har)))) _ _ hDcap.
  apply: le_trans (le_trans hB0 hC0) _.
  have e0 : t/(a*r)=(t/r)*a^-1 by rewrite invfM [a^-1*r^-1]mulrC mulrA.
  have e1 : S*((t/r)^+nc*(a^-1)^+nc)=S*(a^-1)^+nc*(t/r)^+nc by ring.
  rewrite e0 exprMn e1.
  have hS0 : S <= 1+S by rewrite lerDr.
  exact: (@ler_wpM2r R _ hb _ _ (@ler_wpM2r R _ hPow _ _ (@ler_wpM2r R _ hAi _ _ hS0))).
have [d0 [hd0 hDcap]] := @hRestrict t ht htr.
have hT := @giusti_10_7_half_cube_nested R n t r htr.
have hMQ := @measurable_function_for_restricted_measure R E HT (mu (Q r)) (hM (Q r))
  (Q t) _ (hGB (lift ord0 s)).1.
rewrite (@measure_restrict_nested_subset R E Leb (Q r) (Q t) hT) in hMQ.
have [avg [dz [hMean [hI hB0]]]] := @giusti_10_27_gradient_mean_comparison R m k E (mu (Q t)) (hM (Q t))
  H0 (mass t) d0 (L0) htMass htE hMQ hd0.
exists avg,dz; split=> //; split=> //.
apply: le_trans (le_trans hB0 hDcap) _.
have hAt : a <= t/r by rewrite (@ler_pdivlMr R _ _ _ hr); exact: ltW htA.
have hp : a^+nc <= (t/r)^+nc := lerXn2r nc (ltW ha) (ltW (divr_gt0 ht hr)) hAt.
have hL := @ler_wpM2l R ((a^-1)^+nc) hAi _ _ hp.
have e0 : (a^-1)^+nc*a^+nc = 1 by rewrite -exprMn mulVf ?gt_eqF // expr1n.
rewrite e0 in hL.
have h1 : 1 <= 1+S by rewrite lerDl.
have hL0 := @ler_wpM2r R _ (mulr_ge0 hAi hPow) _ _ h1.
rewrite mul1r mulrA in hL0.
have hFinal := @ler_wpM2r R _ hb _ _ (le_trans hL hL0).
by rewrite mul1r in hFinal.
Qed.
End BoundaryHessianTangentialGeneralComparison.
