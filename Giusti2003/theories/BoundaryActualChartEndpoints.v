(** Giusti (2003), section 10.3, the regular-boundary argument.
    Restrict the flattened Dirichlet equation and its actual
    weak Hessian to half-cubes in the spherical chart. The
    cutoff for the approximation is constant on these cubes. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerNormTopologyAdapters InnerProductUP NormBoundedLinearTopology
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP NormClassOneUP NormRegularity
  NormHigherCurveDerivativeUP CurrentMapDifferential EllipticSystemForms SymmetricForms SymmetricOperatorNorm EuclideanRankOneInner
  HomCompositionDeterminant EuclideanCoordinateSplit VectorDaniellHypotheses FiniteNormMetricPolish
  ExtendedRealOrderLimit RealErrorOrderLimit RealScalarOrderLimits RealFiniteOrderLimitSum
  EuclideanLebesgueDimensions MeasureUP MeasureFiniteClosure MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasurableAlmostModification
  AdmissibleDeformationRectifiableRestriction BorelRegularMeasureUP EllipticTestExtension
  PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic EllipticL2SquaredIntegral
  RestrictedTotalLone TotalScalarCutoff MeasurableGraphEquivalence MeasurableZeroExtension VectorDaniellPairingMeasurability RadialHolderExtensionPolar.
From Federer Require Import TotalScalarLpUP NormRegularityOperations GradientKernelConvolution
  EllipticLegendreSufficiency.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation MollificationLpRestriction.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryHalfBall BallBoundaryChartRegularity BallBoundaryChartLipschitz
  BoundaryChartEnergyIntegral BoundaryPrincipalEnergy BoundaryQuotientComponentBound BoundarySquareRestriction
  BoundaryNormalSecondEstimate.
From Giusti2003 Require Import BoundaryBallChartVolumeData BoundaryChartFrozenDomain
  BoundaryRoundPatchCutoff BoundaryRoundPatchMeasure BoundaryWeakDerivativeAgreement BoundaryChartZeroTraceTest.
From Federer Require Import MeasureIntegralGraphEquivalence FiniteBorelProductRestriction
  BorelFunctionUP RealMetricBackground RealPower RealPowerExponentOrder.
From Giusti2003 Require Import BoundaryBallPoleHessian BoundaryVolumeEquationRestriction
  BoundaryMatchingTraceSubtraction BoundaryHalfCube BoundaryHalfCubeCutoff BoundarySquareRestriction
  BoundaryDirichletZeroExtension BoundaryWeakDerivativeRestriction BoundaryHessianFullMoment
  BoundaryGradientCoordinateLtwo DirichletGradientAssembly BoundaryHessianCoefficientContraction.
From Giusti2003 Require Import BoundaryBoundedVolumeMoments.
From Giusti2003 Require Import BoundaryChartCubeData BoundaryChartCompactPatch BoundaryChartStrongVolume
  BoundaryVolumeGradientEndpoint BoundaryVolumeHessianEndpoint BoundaryHessianColumnAssembly.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryActualChartEndpoints.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation YT := (inner_metric_space hY).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation ball := [set x : E | `|x| < r].
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation D := (@current_map_differential R n.+1 n.+1 strip chart).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation e := (@coordinate_basis R n.+1).
Local Notation rank_one := (@euclidean_rank_one_hom R n.+1 k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Local Notation fball v := [set x : E | NX x < v].
Local Notation patch v := (half `&` fball v).
Local Notation mu v := (measure_restrict Leb (patch v)).
Local Notation nu := (measure_restrict Leb ball).
Local Notation lambda := (measure_restrict Leb half).
Local Notation VHM := (measure_restrict_is_measure hLeb half).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma T f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).
Local Notation SqH F := (fun x => (NH (F x))^+2).
Local Notation SqY F := (fun x => (NY (F x))^+2).
Local Notation Push F := (@giusti_8_5_chart_gradient R n k r D F).
Local Notation d S theta := (@current_map_differential R n.+1 k S theta).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation LP v f := (total_scalar_lp (mu v) (2:R)%:E f).
Local Notation T W := (fun i l x => [ffun j : 'I_k => W i l j x]).
Local Notation QT W := (@giusti_10_3_tangential_second_square R E n k (T W)).
Local Notation Dcount := (((n.+1*n.+1*k)%N)%:R : R).
Local Notation Wcount := (((n*k+n*n.+1*k)%N)%:R : R).
Variable A : S_m H R^o 2.
Variables (M0 c0 : R).
Hypotheses (hM0 : 0 <= M0) (hA0 : (op A <= M0%:E)%E) (hc0 : 0 < c0)
  (hRank0 : forall v w, c0*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank_one v w) (rank_one v w)).
Local Notation Aflat := (@giusti_8_5_chart_coefficient R n k r D (fun _ => A)).

Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation Hqi s := (@giusti_10_7_half_cube_interior R n s).
Local Notation QM s := (measure_restrict Leb (Q s)).
Local Notation Qhm s := (measure_restrict_is_measure hLeb (Q s)).
Local Notation MY gamma f a := (M gamma YT f /\ I gamma (SqY f) a).
Local Notation MH gamma f a := (M gamma HT f /\ I gamma (SqH f) a).
Local Notation build := (@giusti_10_61_assemble_gradient R n.+1 k).
Local Notation coordSq W x := (\sum_(i < n.+1) \sum_(l < n.+1) \sum_(j < k) (W i l j x)^+2).
Local Notation lp2 s := (total_scalar_lp (QM s) (2:R)%:E).

Local Notation Col W := (fun i x => build (fun l j => W i l j x)).
Local Notation Full G := (fun x => \sum_(i < n.+1) (NH (G i x))^+2).
Local Notation Sqr G := (fun x => (NH (G x))^+2).
Local Notation rate s := (real_power s n.+1%:R).

Theorem giusti_10_13_ball_actual_chart_endpoints :
  exists outer r0 beta K0 K1 K2 K3,
    0 < r0 /\ r0 < outer /\ outer <= 1 /\
    0 < beta /\ beta < n.+1%:R /\ n.+1%:R <= beta+2 /\
    0 <= K0 /\ 0 <= K1 /\ 0 <= K2 /\ 0 <= K3 /\
    forall (u g : X -> Y) (F : X -> H) (theta : nat -> X -> Y) a b g0 (a_j b_j : nat -> R) vmax,
      MY nu u a -> MH nu F b -> MY nu g g0 -> 0 <= vmax ->
      (forall x, NY (g x) <= vmax) ->
      (forall phi, is_elliptic_system_test ball phi -> exists s : R,
        I nu (fun x => elliptic_form_value A (F x) (d ball phi x)) s /\
        I nu (fun x => dot (g x) (phi x)) s) ->
      (forall j, is_elliptic_system_test ball (theta j)) ->
      (forall j, MY nu (fun x => theta j x-u x) (a_j j)) ->
      (forall j, MH nu (fun x => d ball (theta j) x-F x) (b_j j)) ->
      Lim a_j -> Lim b_j ->
      let E0 := 2*(a+b+g0)+vmax^+2 in
      exists W : 'I_n.+1 -> 'I_n.+1 -> 'I_k -> X -> R,
        (forall i, M (QM outer) HT (Col W i)) /\
        (forall i j, lp2 outer (fun x => Push F x (e i) j)) /\
        (forall i l j, lp2 outer (W i l j) /\ @has_weak_derivative R n.+1 (Q outer) (Hqi outer) 1%N
          (gt_one_coordinate_multiindex i) (fun x => Push F x (e l) j) (W i l j)) /\
        forall s, 0 < s -> s < r0 ->
          (exists q, MH (QM s) (Push F) q /\ q <= K0*E0*real_power s beta) /\
          (exists L q, MH (QM s) (fun x => Push F x-L) q /\ q <= K1*E0*rate s) /\
          (exists q, I (QM s) (Full (Col W)) q /\ q <= K2*E0*real_power s beta) /\
          (exists avg q, I (QM s) (Full (fun i x => Col W i x-build (avg i))) q /\ q <= K3*E0*rate s).
Proof.
have hChart := @giusti_10_13_ball_chart_cube_data R n k r hr A M0 c0 hM0 hA0 hc0 hRank0.
destruct hChart as (d0 & outer & c & M1 & L1 & L2 & K & A1 & omega &
  hd0 & hd3 & hOut & hOut1 & hQd & hK & hCoef & hBound & hLip & hBorel & hL1 & hL2 &
  hc & hM1 & hA1 & hRank & hOm & hFreeze & hMod & hData).
pose U := Q outer.
pose S := [set x : E | NX x <= r/3].
have [hS [hStrip hS0]] := @giusti_10_13_chart_compact_round_patch R n r hr.
have hUS x (hx : U x) : S x := le_trans (ltW (@hQd x hx)) hd3.
have eA x (hx : U x) : A1 x=Aflat x := @hCoef x (@hQd x hx).
have [hUM hVol] := @giusti_10_7_half_cube_volume R n outer hOut.
pose mass := outer*(2*outer)^+n.
have hm0 : 0 <= mass := mulr_ge0 (ltW hOut) (exprn_ge0 _ (mulr_ge0 (ler0n R 2) (ltW hOut))).
have hmE : QM outer setT=mass%:E by rewrite /measure_restrict setIT hVol.
have hVar x y (hx : U x) (hy : U y) : (op (A1 x-A1 y)%R <= (L1*NX (x-y))%:E)%E :=
  @hLip y x (@hQd y hy) (@hQd x hx).
have [P [C0 [L0 [hC0 [hL0 [hP0 [hPL hStrong]]]]]]] :=
  @giusti_10_13_chart_strong_volume_equation R n k r hr A U (Hqi outer) hUM A1 eA S hS hStrip hUS
    M1 L1 mass (ltW hM1) hL1 hm0 hmE (fun x _ => hBound x) hVar.
pose Lp := L0*Num.sqrt n.+1%:R.
have hLp : 0 <= Lp := mulr_ge0 hL0 (sqrtr_ge0 _).
have hPs s (hs : 0 < s) (hS' : s < outer) x (hx : Q s x) w : NY (P x w-P 0 w) <= (Lp*s)*NH w.
  have hxU := @giusti_10_7_half_cube_nested R n s outer (ltW hS') x hx.
  have h := @hPL 0 x w hS0 (@hUS x hxU).
  rewrite subr0 in h.
  have hR := @giusti_10_7_half_cube_radius R n s hs x hx.
  apply: le_trans h _.
  apply: (@ler_wpM2r R _ (inner_norm_nonnegative hH w) _ _).
  have eL : Lp*s=L0*(Num.sqrt n.+1%:R*s) by rewrite /Lp mulrA.
  rewrite eL.
  exact: (@ler_wpM2l R _ hL0 _ _ hR).
pose eta := (2:R)^-1.
have hEta : 0 < eta by rewrite /eta invr_gt0 ltr0n.
have hEta1 : eta < 1 by rewrite /eta invf_lt1 ?ltr1n.
have hHess0 := @giusti_10_13_chart_volume_hessian_endpoints R n k A1 (Aflat (0%R:X)) outer L2 c M1 eta omega
    hOut hOut1 hL2 hBorel hc hRank hM1 hEta hEta1 hA1 hOm hFreeze hMod
    P C0 Lp hC0 hLp hP0 hPs (fun x _ => hBound x).
destruct hHess0 as (beta & r0 & Kh0 & Kh1 & hBeta & hBetaM & hBetaM2 & hr0 & hr0O & hKh0 & hKh1 & hHess).
have [Kg0 [hKg0 hRaw]] := @giusti_10_13_volume_gradient_raw_endpoint R n k A1 (Aflat (0%R:X)) outer L2 c M1 eta omega
  hOut hOut1 hBorel hc hRank hM1 hEta hEta1 hA1 hOm hFreeze hMod beta hBeta hBetaM.
have [Kg1 [hKg1 hCentre]] := @giusti_10_13_volume_gradient_centred_endpoint R n k A1 (Aflat (0%R:X)) outer L2 c M1 eta omega
  hOut hOut1 hL2 hBorel hc hRank hM1 hEta hEta1 hA1 hOm hFreeze hMod.
exists outer,r0,beta,(Kg0*K),(Kg1*K),(Kh0*K),(Kh1*K).
split=> //; split=> //; split=> //; split=> //; split=> //; split=> //.
split; first exact: mulr_ge0 hKg0 hK.
split; first exact: mulr_ge0 hKg1 hK.
split; first exact: mulr_ge0 hKh0 hK.
split; first exact: mulr_ge0 hKh1 hK.
move=> u g F theta a b g0 a_j b_j vmax hu hF hg hV hVmax hWeak hSmooth ha hb hLa hLb E0.
have data := @hData u g F theta a b g0 a_j b_j vmax hu hF hg hV hVmax hWeak hSmooth ha hb hLa hLb.
destruct data as (u' & g' & F' & W & b0 & b1 & hTrace & hF' & hPush & _ & hb0 & hb1 &
  hEq & hEqu & hLoad & hLP & hW & hWS).
have [q [hq eq]] := @giusti_10_38_assembled_hessian_moments R E n.+1 k (QM outer) (Qhm outer) W b1
  (fun i l j => (hW i l j).1) hWS.
have hW' i l j : @has_weak_derivative R n.+1 U (Hqi outer) 1%N (gt_one_coordinate_multiindex i)
    (fun x => F' x (e l) j) (fun x => Col W i x (e l) j).
  have e0 : (fun x => Col W i x (e l) j) = W i l j by apply: funext=> x; rewrite giusti_10_61_assembled_gradientE.
  by rewrite e0; exact: (hW i l j).2.
have hAE := @hStrong F' g' W hLP hW hEqu.
pose B := K*vmax^+2.
have hB : 0 <= B := mulr_ge0 hK (sqr_ge0 _).
have hBudget : b0+B+(\sum_i q i) <= K*E0.
  rewrite eq /B /E0.
  have e0 : K*(2*(a+b+g0)+vmax^+2) = K*(a+b+g0)+K*vmax^+2+K*(a+b+g0) by ring.
  rewrite e0.
  exact: lerD (lerD hb0 (lexx _)) hb1.
have hSq x : 0 <= coordSq W x.
  by apply: sumr_ge0=> i _; apply: sumr_ge0=> l _; apply: sumr_ge0=> j _; exact: sqr_ge0.
have hTot := @total_integral_nonnegative R E (QM outer) _ _ (Qhm outer) hSq hWS.
rewrite lee_fin in hTot.
have hBudget' : b0+B <= K*E0 by apply: le_trans _ hBudget; rewrite eq lerDl.
have hRawTr s (hSub : Q s `<=` U) q0 : MH (QM s) F' q0 -> MH (QM s) (Push F) q0.
  move=> [hfm hfi]; split.
  - apply: (@measurable_function_almost_equal R E HT (QM s) (Qhm s) _ _ hfm).
    apply: (@measure_almost_equal_total R E HT (QM s) _ _).2.
    apply: (@measure_almost_everywhere_mono R E (QM s) (Qhm s) _ _ _
      (@measure_restrict_almost_everywhere_set R E Leb hLeb (Q s)))=> x hx.
    exact: hPush x (hSub x hx).
  apply: (@measure_integral_almost_equal R E (QM s) (Qhm s) _ _ _ hfi).
  apply: (@measure_almost_everywhere_mono R E (QM s) (Qhm s) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb (Q s)))=> x hx.
  exists ((NH (Push F x))^+2)%:E; rewrite !real_total_integrand_graph.
  by rewrite (hPush x (hSub x hx)).
have hPushF := @hRawTr outer (fun x hx => hx) b0 hF'.
have hb0p := @total_integral_nonnegative R E (QM outer) _ _ (Qhm outer)
  (fun x => sqr_ge0 (NH (Push F x))) hPushF.2.
rewrite lee_fin in hb0p.
exists W; split; first by move=> i; exact: (hq i).1.
split.
- move=> i j.
  exact: (@giusti_10_3_square_moment_entry_bound R E n.+1 k (QM outer) (Qhm outer)
    (Push F) hPushF.1 b0 (Num.sqrt b0) i j (sqrtr_ge0 _) hPushF.2 ltac:(by rewrite sqr_sqrtr)).1.
split.
- move=> i l j; split; first exact: (hW i l j).1.
  apply: (@giusti_10_3_weak_derivative_almost_agreement R n.+1 U (Hqi outer) hUM
    1%N (gt_one_coordinate_multiindex i) _ _ _ _ (hW i l j).2).
  + apply: (@measure_almost_everywhere_mono R E (QM outer) (Qhm outer) _ _ _
      (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
    change (F' x (e l) j=Push F x (e l) j).
    by rewrite hPush.
  by apply: (@measure_almost_everywhere_mono R E (QM outer) (Qhm outer) _ _ _
      (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x _.
move=> s hs hS'.
have hso := lt_trans hS' hr0O.
have hqOut := @giusti_10_7_half_cube_nested R n s outer (ltW hso).
have hTr J q0 : MH (QM s) (fun x => F' x-J) q0 -> MH (QM s) (fun x => Push F x-J) q0.
  move=> [hm hI].
  have hHere := @measure_restrict_almost_everywhere_set R E Leb hLeb (Q s).
  split.
  - apply: (@measurable_function_almost_equal R E HT (QM s) (Qhm s) _ _ hm).
    apply: (@measure_almost_equal_total R E HT (QM s) _ _).2.
    apply: (@measure_almost_everywhere_mono R E (QM s) (Qhm s) _ _ _ hHere)=> x hx.
    change (F' x-J=Push F x-J).
    by rewrite (hPush x (hqOut x hx)).
  apply: (@measure_integral_almost_equal R E (QM s) (Qhm s) _ _ _ hI).
  apply: (@measure_almost_everywhere_mono R E (QM s) (Qhm s) _ _ _ hHere)=> x hx.
  exists ((NH (Push F x-J))^+2)%:E; rewrite !real_total_integrand_graph.
  by rewrite (hPush x (hqOut x hx)).
have hScale (A0 Z p : R) (hA : 0 <= A0) (hZ : Z <= K*E0) :
    A0*Z*real_power s p <= A0*K*E0*real_power s p.
  have e : A0*K*E0=A0*(K*E0) by rewrite mulrA.
  rewrite e.
  exact: (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ (@ler_wpM2l R _ hA _ _ hZ)).
have [a0 [ha0 ha0K]] := @hRaw u' g' F' b0 B hTrace hF' hB hEq hLoad s hs (ltW hso).
split.
- exists a0; split; last exact: le_trans ha0K (hScale Kg0 _ _ hKg0 hBudget').
  exact: (@hRawTr s hqOut a0 ha0).
split.
- have [J [a1 [ha1 hA1G]]] := @hCentre u' g' F' b0 B hTrace hF' hB hEq hLoad s hs (ltW hso).
  exists J,a1; split; first exact: hTr ha1.
  exact: le_trans hA1G (hScale Kg1 _ _ hKg1 hBudget').
have [[a2 [ha2 /andP[_ hA2]]] [avg [a3 [ha3 /andP[_ hA3]]]]] :=
  @hHess u' g' F' (Col W) b0 q B hTrace hF' hB hEq hLoad hW' hq hAE s hs hS'.
split.
- exists a2; split; first exact ha2.
  exact: le_trans hA2 (hScale Kh0 _ _ hKh0 hBudget).
exists avg,a3; split; first exact ha3.
exact: le_trans hA3 (hScale Kh1 _ _ hKh1 hBudget).
Qed.
End BoundaryActualChartEndpoints.
