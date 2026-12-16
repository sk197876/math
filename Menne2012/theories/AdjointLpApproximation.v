(** Menne (2012), Lemmas 7.6 and 7.8, pp. 41–42.
    For an essentially bounded value and weak gradient, the
    contracted smooth tests approximate the first-order Sobolev
    components at each finite exponent above one. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormInequalities InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom FiniteCoordinates FieldCoordinateFunctional
  EllipticIntegrationByParts GradientKernelConvolution EuclideanCoordinateMetric HomCompositionDeterminant
  CurrentMapDifferential EllipticSystemForms EllipticTestExtension
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP PartialFunctionBasic
  MeasureAlmostUP MeasureAlmostBasic RadialHolderExtensionPolar
  MeasurableNormPower PartialNormPower MeasurableGraphEquivalence VectorDaniellPairingMeasurability ExtendedRealOrderTopology
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FiniteNormMetricPolish
  RealPower MeasurableTotalBasic BorelFunctionBasic RealMetricBackground NormMetricScaleContinuity.
From GT2001 Require Import PotentialLpHolder.
From Giusti2003 Require Import BoundaryScalarProjectionMoment BoundarySmoothTestMoments BoundaryActualTraceErrors.
From Menne2012 Require Import AdjointContractionGradient AdjointSummableTests AdjointEssentialLpError.
From Menne2012 Require Import AdjointTestValueBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointLpApproximation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation d S f := (@current_map_differential R m k S f).
Local Notation e := (@coordinate_basis R m).
Local Notation I g a := (is_measure_integral Leb (real_total_integrand g) a%:E).
Local Notation Meas T f := (is_measure_measurable_function Leb (partial_function_total (f : E -> T))).
Variable a : X.
Variable r : R.
Local Notation U := [set x : E | NX (x-a)<r].
Variable p : R.
Hypothesis hp : 1 < p.
Local Notation L := (total_scalar_lp Leb p%:E).
Local Notation N := (finite_total_scalar_lp_norm Leb p%:E).

Local Lemma menne_7_8_test_projection_power_error
    (V : lmodType R) (dot : V -> V -> R) (hV : is_inner_product dot)
    (P : Hom V R^o) (hP : forall v, `|P v| <= inner_norm hV v) (f : X -> V) b eps :
  0 < eps -> Meas (inner_metric_space hV) f ->
  I (fun x => real_power (inner_norm hV (f x)) p) b ->
  b < real_power eps p -> L (fun x => P (f x)) /\ N (fun x => P (f x)) < eps.
Proof.
move=> he hf hb hB.
have hp0 := lt_trans ltr01 hp.
have hM := @giusti_10_3_scalar_projection_measurable R E V dot hV Leb hm P (hom_linear P) hP f hf.
have hPower := @measurable_norm_positive_power R E R^o (fun z => `|z|) (@scalar_absolute_value_norm R)
  Leb hm p (total_scalar_function (fun x => P (f x))) hp0 hM.
pose g x := real_power `|P (f x)| p.
have hMeas : is_measure_measurable_function Leb (real_total_integrand g).
  apply: (measurable_function_graph_equivalent _ hPower)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  split.
  - by move=> [y [hy hz]]; change (P (f x)=y) in hy; rewrite -hy in hz.
  by move=> hz; exists (P (f x)).
have hDom x : `|g x| <= real_power (inner_norm hV (f x)) p.
  rewrite (ger0_norm (real_power_nonnegative _ _)).
  exact: (@real_power_monotone R _ _ p (normr_ge0 _) (hP _) hp0).
have [c [hc hC]] := @real_total_dominated_integral R E Leb hm _ _ b hMeas hb hDom.
have hc0 : 0 <= c.
  have h := @total_integral_nonnegative R E Leb _ _ hm (fun x => real_power_nonnegative _ _) hc.
  by rewrite lee_fin in h.
have hcB : c <= b by move: hC; rewrite ger0_norm.
have [hL hN] := @gt_scalar_lp_of_power R E Leb hm p (fun x => P (f x)) c (ltW hp) hc0 hM hc.
split=> //; rewrite hN.
have heP : 0 <= real_power eps p := real_power_nonnegative _ _.
have h := @real_power_strict_monotone R c (real_power eps p) p^-1 hc0
  (le_lt_trans hcB hB) ltac:(by rewrite invr_gt0).
by move: h; rewrite real_power_root_cancel ?ltW.
Qed.

Theorem menne_7_8_bounded_gradient_lp_approximants
    (u : X -> Y) (F : X -> H) b c V M :
  0 < r -> 0 <= V -> 0 <= M ->
  (forall z, r < NX (z-a) -> u z=0) ->
  Meas YT u -> Meas HT F ->
  I (fun z => NY (u z)) b -> I (fun z => NH (F z)) c ->
  @menne_adjoint_has_weak_gradient R m k u F ->
  measure_almost_everywhere Leb [set x | NY (u x) <= V] ->
  measure_almost_everywhere Leb [set x | NH (F x) <= M] ->
  forall eps : R, 0 < eps -> exists theta,
    is_elliptic_system_test U theta /\
    (forall j, L (fun x => theta x j-u x j) /\ N (fun x => theta x j-u x j) < eps) /\
    (forall i j, L (fun x => d setT theta x (e i) j-F x (e i) j) /\
      N (fun x => d setT theta x (e i) j-F x (e i) j) < eps) /\
    (forall x, U x -> NH (d U theta x) <= M+eps).
Proof.
move=> hr hV0 hM0 hOff hu hF hb hc hWeak hV hM eps he.
pose B0 := (M+1)*(3*r)+V.
pose B1 := 2*M+1.
have hB0 : 0 <= B0 := addr_ge0
  (mulr_ge0 (addr_ge0 hM0 ler01) (mulr_ge0 (ler0n R 3) (ltW hr))) hV0.
have hB1 : 0 <= B1 := addr_ge0 (mulr_ge0 (ler0n R 2) hM0) ler01.
pose C0 := real_power B0 (p-1).
pose C1 := real_power B1 (p-1).
pose C := C0+C1.
have hC0 : 0 <= C0 := real_power_nonnegative _ _.
have hC1 : 0 <= C1 := real_power_nonnegative _ _.
have hC : 0 <= C := addr_ge0 hC0 hC1.
have hP : 0 < real_power eps p := real_power_strictly_positive _ he.
have hCplus : 0 < C+1 by lra.
pose delta := Order.min (Order.min 1 eps) (real_power eps p/(C+1)).
have hd0 : 0 < delta by rewrite /delta !lt_min ltr01 he divr_gt0.
have hd1 : delta <= 1 by rewrite /delta !ge_min lexx.
have hdE : delta <= eps by rewrite /delta !ge_min lexx !orbT.
have hdB : delta <= real_power eps p/(C+1) by rewrite /delta ge_min lexx orbT.
have hDC : (C+1)*delta <= real_power eps p.
  have h := (@ler_wpM2r R (C+1) (ltW hCplus) _ _ hdB).
  by move: h; rewrite divfK ?gt_eqF // [delta*(C+1)]mulrC.
have hDe : C*delta < real_power eps p.
  apply: lt_le_trans _ hDC.
  by rewrite (ltr_pM2r hd0) ltrDl.
have hMeasNorm (V0 : lmodType R) (dot : V0 -> V0 -> R) (hInner : is_inner_product dot)
    (f : E -> V0) : Meas (inner_metric_space hInner) f -> Meas (real_norm_metric_space (inner_norm_real_norm hInner)) f.
  move=> hf.
  pose id0 (v : inner_metric_space hInner) : real_norm_metric_space (inner_norm_real_norm hInner) := v.
  have hContinuous : continuous id0.
    apply: (@metric_fixed_lipschitz_continuous R _ _ _ 1 ler01)=> x y.
    by rewrite real_norm_metric_distanceE inner_metric_distanceE mul1r.
  change (Meas (real_norm_metric_space (inner_norm_real_norm hInner)) (fun x => id0 (f x))).
  exact (@measurable_total_borel_postcomposition R E (inner_metric_space hInner)
    (real_norm_metric_space (inner_norm_real_norm hInner)) Leb hm f id0 hf
    (continuous_borel_function hContinuous)).
have [theta [d0 [d1 [ht [hFull [hI0 [hI1 [hD0 [hD1 hdBnd]]]]]]]]] :=
  @menne_7_8_summable_adjoint_test_approximation R m k a r M b c u F
    hr hM0 hOff (@hMeasNorm Y _ hY u hu) (@hMeasNorm H _ hH F hF) hb hc hWeak hM delta hd0.
have hYlim x : NY (theta x) <= (M+1)*(3*r).
  apply: le_trans (@menne_7_8_ball_test_value_bound R n k a r (M+delta) theta hr
    (addr_ge0 hM0 (ltW hd0)) ht hdBnd x) _.
  exact: (@ler_wpM2r R _ (mulr_ge0 (ler0n R 3) (ltW hr)) _ _ (lerD (lexx _) hd1)).
have hFglob x : NH (d setT theta x) <= M+1.
  have [hDOn hDOff] := @elliptic_test_restricted_gradient R m k U theta ht.
  case: (pselect (U x))=> hx.
  - rewrite hDOn //; exact: le_trans (hdBnd x hx) (lerD (lexx _) hd1).
  by rewrite hDOff // inner_norm0 addr_ge0 ?ler01.
pose g0 x := NY (theta x-u x).
pose g1 x := NH (d setT theta x-F x).
have hA0 : measure_almost_everywhere Leb [set x | 0 <= g0 x <= B0].
  apply: (@measure_almost_everywhere_mono R E Leb hm _ _ _ hV)=> x hx.
  apply/andP; split; first exact: inner_norm_nonnegative.
  rewrite /g0; apply: le_trans (inner_norm_triangle hY _ _) _.
  by rewrite inner_normN; exact: lerD (hYlim x) hx.
have hA1 : measure_almost_everywhere Leb [set x | 0 <= g1 x <= B1].
  apply: (@measure_almost_everywhere_mono R E Leb hm _ _ _ hM)=> x hx.
  apply/andP; split; first exact: inner_norm_nonnegative.
  rewrite /g1; apply: le_trans (inner_norm_triangle hH _ _) _.
  rewrite inner_normN.
  have e0 : B1=(M+1)+M by rewrite /B1; ring.
  by rewrite e0; exact: lerD (hFglob x) hx.
have [q0 [hq0 /andP[_ hQ0]]] := @menne_7_8_essential_lone_error_power R E Leb hm p B0 d0 g0
  hp hB0 hA0 hI0.
have [q1 [hq1 /andP[_ hQ1]]] := @menne_7_8_essential_lone_error_power R E Leb hm p B1 d1 g1
  hp hB1 hA1 hI1.
have hQ0' : q0 < real_power eps p.
  apply: le_lt_trans (le_trans hQ0 (@ler_wpM2l R C0 hC0 _ _ (ltW hD0))) _.
  apply: le_lt_trans _ hDe.
  by apply: (@ler_wpM2r R _ (ltW hd0)); rewrite /C lerDl.
have hQ1' : q1 < real_power eps p.
  apply: le_lt_trans (le_trans hQ1 (@ler_wpM2l R C1 hC1 _ _ (ltW hD1))) _.
  apply: le_lt_trans _ hDe.
  by apply: (@ler_wpM2r R _ (ltW hd0)); rewrite /C lerDr.
have [[_ [hTheta _]] [_ [hDTheta _]]] :=
  @giusti_10_3_smooth_test_quadratic_moments R m k setT theta
    (@elliptic_test_whole_extension R m k U theta ht).
have eT : measure_restrict Leb setT = Leb by apply: funext=> S; rewrite /measure_restrict setTI.
rewrite eT in hTheta hDTheta.
have hSepY := @finite_norm_metric_separable R Y NY GY k (@coordinate_basis R k) (@coordinate_basisP R k).
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSepH := @finite_norm_metric_separable R H NH GH _ _ hBasis.
have hMeas0 := @giusti_10_5_actual_field_difference_measurable R E Y dotY hY Leb hm hSepY theta u hTheta hu.
have hMeas1 := @giusti_10_5_actual_field_difference_measurable R E H dotH hH Leb hm hSepH (d setT theta) F hDTheta hF.
exists theta; split=> //; split.
- move=> j.
  pose P := @field_coordinate_functional R k j.
  have h := @menne_7_8_test_projection_power_error Y dotY hY P
    (@euclidean_coordinate_norm_bound R k j) _ q0 eps he hMeas0 hq0 hQ0'.
  have e0 : (fun x => P (theta x-u x)) = (fun x => theta x j-u x j).
    by apply: funext=> x; rewrite (linearB (hom_as_linear P)).
  by rewrite e0 in h.
split; last by move=> x hx; exact: le_trans (hdBnd x hx) (lerD (lexx _) hdE).
move=> i j.
pose P := hom_comp (@field_coordinate_functional R k j) (@hom_evaluation R m k (e i)).
have hB x : `|P x| <= NH x by rewrite /P hom_compE hom_evaluationE; exact: hom_entry_le_norm.
have h := @menne_7_8_test_projection_power_error H dotH hH P hB _ q1 eps he hMeas1 hq1 hQ1'.
have e0 : (fun x => P (d setT theta x-F x)) = (fun x => d setT theta x (e i) j-F x (e i) j).
  by apply: funext=> x; rewrite (linearB (hom_as_linear P)).
by rewrite e0 in h.
Qed.
End AdjointLpApproximation.
