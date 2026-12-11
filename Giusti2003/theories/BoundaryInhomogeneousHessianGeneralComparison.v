(** Giusti (2003), section 10.2, proof of (10.39). Compare
    the oscillation of the Hessian with that of the homogeneous
    part on the concentric half-cube. The signed volume moment
    is the datum for the zero-trace comparison. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerProductUP
  HilbertFormCompactness RealNormUP NormDifferentialUP Hom CurrentMapDifferential
  EllipticSystemForms EllipticSymbolOperator SymmetricForms MeasureUP
  MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP TotalScalarLpClosure
  RealPower EuclideanBallVolume TopologicalBorel TotalScalarCutoff Bilinear
  EuclideanRankOneInner EuclideanStiefelInnerSplitting InnerProductRestriction
  SymmetricOperatorNorm RealMetricBackground BorelFunctionUP BorelFunctionBasic NormRegularityOperations
  HomCompositionDeterminant FiniteNormMetricPolish RadialHolderExtensionPolar LatticeL1ApproximationLaws
  EllipticTestExtension EllipticFiniteTestIntegrals ClassOneWeakHarmonic MeasureAlmostUP MeasureAlmostBasic
  ExtendedRealOrderLimit EuclideanCoordinateMetric FieldCoordinateFunctional
  EllipticLegendreSufficiency MeasureIntegralUniqueness.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundaryZeroExtendedField BoundaryScalarProjectionMoment BoundaryChartZeroTraceTest.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative.
From Giusti2003 Require Import BoundaryLocalisedVolumeHessian BoundaryNormalSecondEstimate BoundaryHessianFullMoment.
From Giusti2003 Require Import BoundaryTangentialDerivativeIteration BoundarySquareRestriction
  DirichletGradientAssembly BoundaryWeakDerivativeRestriction.
From Giusti2003 Require Import BoundaryHalfCubeVolumeHessian BoundaryDirichletZeroExtension
  BoundaryMatchingTraceSubtraction BoundaryHessianComparisonSplit BoundaryHalfCubeHessianDecay
  BoundaryHessianDifferenceMoments BoundaryHessianCentredComparison BoundaryHalfCubeHessianOscillation
  BoundaryNormalAffineTests BoundaryGradientMeanComparison BoundaryTraceDifferenceMoment.
From Giusti2003 Require Import BoundaryHalfCubeHessianGeneralComparison.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryInhomogeneousHessianGeneralComparison.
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
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation Qi s := (@giusti_10_7_half_cube_interior R n s).
Local Notation cube s := (@giusti_10_20_full_cube R n s).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Local Notation cut W := (@giusti_10_1_zero_field R E _ W).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Variables (A : S_m H R^o 2) (c : R).
Hypotheses (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).
Local Notation a := (elliptic_form_value A).


Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation RT := (real_line_metric R).
Local Notation op := (symmetric_operator_norm GH.1 NS).
Local Notation e := (@coordinate_basis R m).
Local Notation W0 r := (r/2).
Local Notation Wsq W x := (\sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).
Variable M0 : R.
Hypotheses (hM0 : 0 < M0) (hA : (op A <= M0%:E)%E).


Variable eta : R.
Local Notation TD s u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => cube (eta^+j*s)) 0%N u F).
Local Notation Trace u F := (@giusti_10_32_flat_trace R n k u F).
Local Notation col Z i x := (@giusti_10_61_assemble_gradient R m k (fun l j => Z i l j x)).
Local Notation Full G x := (\sum_(i < m) (NH (G i x))^+2).
Local Notation weak r i := (has_weak_derivative (Qi r) (gt_one_coordinate_multiindex i)).
Local Notation entry F l j := (fun x => F x (e l) j).


Hypotheses (hEta : 0 < eta) (hEta1 : eta < 1).
Local Notation sq F := (fun x => (NH (F x))^+2).
Local Notation p := (m.+2).
Local Notation hp := ((2:R)^+p).
Local Notation sub F L := (fun x : X => F x-L).
Local Notation MP s := (s*(2*s)^+n).
Local Notation cen F avg := (fun i => sub (F i) (@giusti_10_61_assemble_gradient R m k (avg i))).
Local Notation mean s F avg := (forall i l j, I (Q s) (entry (F i) l j) (avg i l j*MP s)).
Local Notation normal := (@giusti_10_25_normal_affine_gradient R n k).


Theorem giusti_10_39_half_cube_general_comparison_with_volume_moment :
  exists C : R, 0 <= C /\ forall r t : R, 0 < r -> 0 < t -> t <= r ->
  forall (u g : X -> Y) (F : X -> H) (G : 'I_m -> X -> H) g0 (b : 'I_m -> R),
    Trace u F -> MY (Q r) g g0 ->
    (forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
      I half (fun x => a (F x) (D phi x)) s /\ I half (fun x => dotY (g x) (phi x)) s) ->
    (forall i l j, weak r i (entry F l j) (entry (G i) l j)) ->
    (forall i, MH (Q r) (G i) (b i)) ->
    forall (L : 'I_m -> H) (d0 : 'I_m -> R),
      (forall i, I (Q r) (sq (sub (G i) (L i))) (d0 i)) ->
      exists avg d, mean t G avg /\ I (Q t) (fun x => Full (cen G avg) x) d /\
      d <= C*((t/r)^+p*(\sum_i d0 i)+g0).
Proof.
have [Cz [hCz hComp]] := @giusti_10_38_half_cube_hessian_comparison_split R n k A c hc hRank M0 hM0 hA eta.
have [Ch [hCh hOsc]] := @giusti_10_31_half_cube_hessian_general_comparison R n k A M0 c eta hM0 hc hEta hEta1 hA hRank.
pose C1 := (4*Ch+1)*hp.
pose C2 := (4*Ch+2)*Cz.
pose C := C1+C2.
have hHp : 0 <= hp by rewrite exprn_ge0 ?ler0n.
have hC1 : 0 <= C1 := mulr_ge0 (addr_ge0 (mulr_ge0 (ler0n R 4) hCh) ler01) hHp.
have hC2 : 0 <= C2 := mulr_ge0 (addr_ge0 (mulr_ge0 (ler0n R 4) hCh) (ler0n R 2)) hCz.
exists C; split; first exact: addr_ge0 hC1 hC2.
move=> r t hr ht htr u g F G g0 b hTrace hg hWeak hD2 hb L d0 hd0.
have hr0 : 0 < W0 r by rewrite divr_gt0 ?ltr0n.
have hr01 : W0 r <= r by rewrite ler_pdivrMr ?ltr0n // -{1}(mulr1 r) ler_pM2l ?ler1n.
have [hUM hVol] := @giusti_10_7_half_cube_volume R n t ht.
have hmT : mu (Q t) setT=(MP t)%:E by rewrite /measure_restrict setIT hVol.
have hm0 : 0 < MP t := mulr_gt0 ht (exprn_gt0 n (mulr_gt0 (ltr0n R 2) ht)).
have hG0 : 0 <= g0.
  have h := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r))
    (fun x => sqr_ge0 (NY (g x))) hg.2.
  by move: h; rewrite lee_fin.
pose B := \sum_i d0 i.
have hD0 i : 0 <= d0 i.
  have h := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r))
    (fun x => sqr_ge0 (NH (G i x-L i))) (hd0 i).
  by move: h; rewrite lee_fin.
have hB : 0 <= B by apply: sumr_ge0=> i _; exact: hD0.
pose P := (t/r)^+p*B.
have hR : 0 <= (t/r)^+p by rewrite exprn_ge0 ?divr_ge0 ?ltW.
have hP : 0 <= P := mulr_ge0 hR hB.
have hFinal x : x <= C1*P+C2*g0 -> x <= C*(P+g0).
  move=> hx; apply: le_trans hx _.
  rewrite -subr_ge0.
  have e0 : C*(P+g0)-(C1*P+C2*g0) = C2*P+C1*g0 by rewrite /C; ring.
  rewrite e0; exact: addr_ge0 (mulr_ge0 hC2 hP) (mulr_ge0 hC1 hG0).
have hRestrict W G0 s q (hs : 0 < s) (hSq : s <= q) (hb0 : forall i : 'I_m, MH (Q q) (W i) (G0 i)) :
    exists d : 'I_m -> R, (forall i, MH (Q s) (W i) (d i) /\ d i <= G0 i).
  have hM := (@giusti_10_7_half_cube_volume R n s hs).1.
  have hSub := @giusti_10_7_half_cube_nested R n s q hSq.
  have hEach i := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb
    (Q q) (Q s) hSub hM (W i) (G0 i) (hb0 i).1 (hb0 i).2.
  have hW i : exists d, MH (Q s) (W i) d /\ d <= G0 i.
    have [hM1 [d [hd hcap]]] := hEach i; by exists d.
  have [d hd] := choice hW.
  by exists d.
have hMV0 i : MH (Q r) (sub (G i) (L i)) (d0 i).
  split; last exact: hd0.
  exact: (@giusti_10_39_shifted_column_measurable R E m k (mu (Q r)) (hm (Q r)) (G i) (L i) (hb i).1).
have [bt hBT] := @hRestrict G b t r ht htr hb.
case: (leP t (W0 r))=> hSmall; last first.
- have [bt0 hBT0] := @hRestrict (fun i => sub (G i) (L i)) d0 t r ht htr hMV0.
  have hEvery i := @giusti_10_27_gradient_mean_comparison R m k E (mu (Q t)) (hm (Q t))
    (G i) (MP t) (bt0 i) (L i) hm0 hmT (hBT i).1.1 (hBT0 i).1.2.
  have hEach i : exists z : (('I_m -> 'I_k -> R)*R)%type,
      (forall l j, I (Q t) (entry (G i) l j) (z.1 l j*MP t)) /\
      I (Q t) (sq (sub (G i) (@giusti_10_61_assemble_gradient R m k z.1))) z.2 /\ z.2 <= bt0 i.
    have [avg [u0 [hM [hu0 hBound]]]] := hEvery i.
    by exists (avg,u0).
  have [w hw] := choice hEach.
  exists (fun i => (w i).1),(\sum_i (w i).2); split; first by move=> i; exact: (hw i).1.
  split.
  + exact: (@elliptic_finite_test_integrals_sum R E (mu (Q t)) (hm (Q t)) 'I_m _ _ (fun i => (hw i).2.1)).
  apply: hFinal.
  have h0 : (\sum_i (w i).2) <= B.
    by apply: ler_sum=> i _; exact: le_trans (hw i).2.2 (hBT0 i).2.
  apply: le_trans h0 _.
  have h1 : (1/2:R) <= t/r.
    rewrite ler_pdivlMr // [(1/2:R)*r]mulrC div1r.
    exact: ltW hSmall.
  have h2 := lerXn2r p (ltW (divr_gt0 ltr01 (ltr0n R 2))) (divr_ge0 (ltW ht) (ltW hr)) h1.
  have h3 := @ler_wpM2l R hp hHp _ _ h2.
  have e0 : hp*((1/2:R)^+p) = 1.
    by rewrite -exprMn div1r mulfV ?pnatr_eq0 // expr1n.
  rewrite e0 in h3.
  have h4 := @ler_wpM2r R B hB _ _ h3.
  rewrite mul1r -mulrA -/P in h4.
  apply: le_trans h4 _.
  rewrite -subr_ge0.
  have e : C1*P+C2*g0-hp*P = 4*Ch*hp*P+C2*g0 by rewrite /C1; ring.
  rewrite e; exact: addr_ge0 (mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 4) hCh) hHp) hP)
    (mulr_ge0 hC2 hG0).
have hS := @hComp r hr u g F G g0 hTrace hg hWeak hD2.
destruct hS as (v & z & Fv & Fz & Gv & Gz & bF & dz & hu & hF & hG & hTD & hFv & hD0v & hZ & hDz & hCap).
have [b0 hb0] := @hRestrict G b (W0 r) r hr0 hr01 hb.
have [b1 hb1] := @hRestrict (fun i => sub (G i) (L i)) d0 (W0 r) r hr0 hr01 hMV0.
have hI0 := @elliptic_finite_test_integrals_sum R E (mu (Q (W0 r))) (hm (Q (W0 r))) 'I_m
  (fun i => sq (G i)) b0 (fun i => (hb0 i).1.2).
have hGv i x : Gv i x = G i x-Gz i x by rewrite hG addrK.
have [dv [hDV hDcap]] := @giusti_10_38_hessian_difference_moments R E m k (mu (Q (W0 r))) (hm (Q (W0 r)))
  G Gz (\sum_i b0 i) dz (fun i => ex_intro _ (b0 i) (hb0 i).1) hZ hI0 hDz.
have hV0 i : MH (Q (W0 r)) (Gv i) (dv i).
  have e : Gv i = fun x => G i x-Gz i x by apply: funext=> x; exact: hGv.
  by rewrite e; exact: hDV.
have [bz hZ0] := choice hZ.
have hZI := @elliptic_finite_test_integrals_sum R E (mu (Q (W0 r))) (hm (Q (W0 r))) 'I_m
  (fun i => sq (Gz i)) bz (fun i => (hZ0 i).2).
have eZ := EFin_inj (measure_integral_unique hZI hDz).
have hVshift i : exists d, I (Q (W0 r)) (sq (sub (Gv (lift ord0 i)) (L (lift ord0 i)))) d /\
    d <= 2*(d0 (lift ord0 i)+bz (lift ord0 i)).
  pose l := lift ord0 i.
  have hE x : Gv l x = G l x + -Gz l x by rewrite hGv.
  have hZ1 : I (Q (W0 r)) (sq (fun x => -Gz l x)) (bz l).
    apply: (measure_integral_graph_equivalent _ (hZ0 l).2)=> x w.
    by rewrite !real_total_integrand_graph inner_normN.
  have [a0 [hA0 hA1]] := @giusti_10_39_shifted_column_comparison R E m k (mu (Q (W0 r))) (hm (Q (W0 r)))
    (Gv l) (G l) (fun x => -Gz l x) (L l) (b1 l) (bz l) hE (hV0 l).1 (hb1 l).1.2 hZ1.
  exists a0; split; first exact hA0.
  exact: le_trans hA1 (@ler_wpM2l R (2:R) (ler0n R 2) _ _ (lerD (hb1 l).2 (lexx _))).
have [vc hvc] := choice hVshift.
have [avg [vOsc [hAvg [hVOsc hVCap]]]] := @hOsc (W0 r) t hr0 ht hSmall v Fv Gv bF dv hTD hFv hD0v hV0 (fun i => L (lift ord0 i)) vc (fun i => (hvc i).1).
have [bz0 hZB] := @hRestrict Gz bz t (W0 r) ht hSmall hZ0.
have [bv0 hVB] := @hRestrict Gv dv t (W0 r) ht hSmall hV0.
have hZI0 := @elliptic_finite_test_integrals_sum R E (mu (Q t)) (hm (Q t)) 'I_m
  (fun i => sq (Gz i)) bz0 (fun i => (hZB i).1.2).
have hSum0 : (\sum_i bz0 i) <= dz by rewrite -eZ; apply: ler_sum=> i _; exact: (hZB i).2.
have [avg0 [uOsc [hAvg0 [hUOsc hUCap]]]] := @giusti_10_39_centred_hessian_comparison R E m k
  (mu (Q t)) (hm (Q t)) (MP t) G Gv Gz avg vOsc (\sum_i bz0 i) hm0 hmT hG
  (fun i => (hBT i).1.1) (fun i => (hVB i).1.1) (fun i => (hZB i).1.1) hVOsc hZI0.
exists avg0,uOsc; split; first exact: hAvg0.
split; first exact: hUOsc.
have hShort (a : 'I_m -> R) : 0 <= a ord0 -> (\sum_(i < n) a (lift ord0 i)) <= \sum_i a i.
  move=> ha.
  have e : (\sum_(i < m) a i)=a ord0+\sum_(i < n) a (lift ord0 i) by rewrite big_ord_recl.
  rewrite e -{1}(add0r (\sum_(i < n) a (lift ord0 i))).
  exact: lerD ha (lexx _).
have hbz0 : 0 <= bz ord0.
  have h := @total_integral_nonnegative R E (mu (Q (W0 r))) _ _ (hm (Q (W0 r)))
    (fun x => sqr_ge0 (NH (Gz ord0 x))) (hZ0 ord0).2.
  by move: h; rewrite lee_fin.
have hVsum : (\sum_i vc i) <= 2*(B+dz).
  have h0 : (\sum_i vc i) <= \sum_(i < n) (2*(d0 (lift ord0 i)+bz (lift ord0 i))).
    by apply: ler_sum=> i _; exact: (hvc i).2.
  have e0 : (\sum_(i < n) (2*(d0 (lift ord0 i)+bz (lift ord0 i)))) =
      2*((\sum_(i < n) d0 (lift ord0 i))+(\sum_(i < n) bz (lift ord0 i))).
    by rewrite -big_split mulr_sumr.
  rewrite e0 in h0; apply: le_trans h0 _.
  rewrite /B -eZ.
  exact: (@ler_wpM2l R (2:R) (ler0n R 2) _ _ (lerD (hShort d0 (hD0 ord0)) (hShort bz hbz0))).
have hRatio0 : 0 <= t/(W0 r) := divr_ge0 (ltW ht) (ltW hr0).
have hRatio1 : t/(W0 r) <= (1:R) by rewrite ler_pdivrMr // mul1r.
have hR0 : 0 <= (t/(W0 r))^+p := exprn_ge0 _ hRatio0.
have hR1 : (t/(W0 r))^+p <= 1.
  have h := lerXn2r p hRatio0 ler01 hRatio1.
  by rewrite expr1n in h.
have eR : (t/(W0 r))^+p = hp*(t/r)^+p.
  rewrite invfM invrK -exprMn; congr (_^+p); ring.
pose X0 := (t/(W0 r))^+p.
have hVcap : vOsc <= 2*Ch*hp*P+2*Ch*Cz*g0.
  apply: le_trans hVCap _.
  apply: (le_trans (@ler_wpM2l R (Ch*X0) (mulr_ge0 hCh hR0) _ _ hVsum)).
  have e0 : Ch*X0*(2*(B+dz)) = 2*Ch*hp*P+2*Ch*(X0*dz).
    rewrite /X0 eR /P; ring.
  rewrite e0; apply: lerD (lexx _) _.
  have hdz : 0 <= dz.
    have hz0 x : 0 <= Full Gz x by apply: sumr_ge0=> i _; exact: sqr_ge0.
    have h := @total_integral_nonnegative R E (mu (Q (W0 r))) _ _ (hm (Q (W0 r))) hz0 hDz.
    by move: h; rewrite lee_fin.
  have h := @ler_wpM2r R dz hdz _ _ hR1.
  rewrite mul1r in h.
  have hD1 := le_trans h hCap.
  have e : 2*Ch*Cz*g0 = 2*Ch*(Cz*g0) by ring.
  rewrite e; exact: (@ler_wpM2l R (2*Ch) (mulr_ge0 (ler0n R 2) hCh) _ _ hD1).
apply: hFinal; apply: le_trans hUCap _.
have h0 := @ler_wpM2l R (2:R) (ler0n R 2) _ _ (lerD hVcap (le_trans hSum0 hCap)).
apply: le_trans h0 _.
rewrite -subr_ge0.
have e0 : C1*P+C2*g0-2*((2*Ch*hp*P+2*Ch*Cz*g0)+Cz*g0) = hp*P.
  by rewrite /C1 /C2; ring.
by rewrite e0 mulr_ge0.
Qed.
End BoundaryInhomogeneousHessianGeneralComparison.
