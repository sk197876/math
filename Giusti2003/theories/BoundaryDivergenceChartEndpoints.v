(** Giusti (2003), Theorem 10.12 and (10.57).
    Use the flat boundary gradient estimates in the spherical
    chart for the zero-trace Laplace divergence equation. *)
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
  BorelFunctionUP RealMetricBackground RealPower RealPowerNaturalHausdorff.
From Giusti2003 Require Import BoundaryBallPoleHessian BoundaryVolumeEquationRestriction
  BoundaryMatchingTraceSubtraction BoundaryHalfCube BoundaryHalfCubeCutoff BoundarySquareRestriction
  BoundaryDirichletZeroExtension BoundaryWeakDerivativeRestriction BoundaryHessianFullMoment
  BoundaryGradientCoordinateLtwo DirichletGradientAssembly.
From Giusti2003 Require Import BoundaryBoundedVolumeMoments.
From Giusti2003 Require Import BoundaryLipschitzHalfCubeFreeze.
From Giusti2003 Require Import BoundaryBallFlattenedDivergence BoundaryDivergenceEquationRestriction
  BoundaryDivergenceEquationLift BoundaryDivergenceChartLoad BoundaryPureDivergenceEndpoints.
From Giusti2003 Require Import BoundaryChartMeasuredApproximation BoundaryChartLocalisedMoment
  BoundaryDivergenceCoefficientFlux BoundaryCampanatoMeanMonotonicity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryDivergenceChartEndpoints.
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


Hypothesis hLaplace : forall P Q0, elliptic_form_value A P Q0=dotH P Q0.
Local Notation rate s := (real_power s n.+1%:R).
Theorem giusti_10_57_actual_chart_gradient_endpoints :
  exists rho beta K0 K1, 0 < rho /\ rho <= 1 /\
    0 < beta /\ beta < n.+1%:R /\ n.+1%:R <= beta+2 /\
    0 <= K0 /\ 0 <= K1 /\
    forall (u : X -> Y) (F f : X -> H) (theta : nat -> X -> Y) a b f0 (a_j b_j : nat -> R) vmax,
      MY nu u a -> MH nu F b -> MH nu f f0 -> 0 <= vmax -> (forall x, NH (f x) <= vmax) ->
      (forall phi, is_elliptic_system_test ball phi -> exists s : R,
        I nu (fun x => elliptic_form_value A (F x) (d ball phi x)) s /\
        I nu (fun x => dotH (f x) (d ball phi x)) s) ->
      (forall j, is_elliptic_system_test ball (theta j)) ->
      (forall j, MY nu (fun x => theta j x-u x) (a_j j)) ->
      (forall j, MH nu (fun x => d ball (theta j) x-F x) (b_j j)) ->
      Lim a_j -> Lim b_j ->
      forall s, 0 < s -> s < rho ->
        (exists q, MH (QM s) (Push F) q /\ q <= K0*(a+b+vmax^+2)*real_power s beta) /\
        (exists L q, I (QM s) (SqH (fun x => Push F x-L)) q /\ q <= K1*(a+b+vmax^+2)*rate s).
Proof.
have [hStrip [hc [hRank [d0 [M1 [L1 [A1 [hd0 [hd3 [hM1 [hL1
    [hFrozen [hCoef [hBound [hBorel [hOsc [hLip hRank1]]]]]]]]]]]]]]]]] :=
  @giusti_10_3_frozen_constant_ball_chart R n k r hr A M0 c0 hM0 hA0 hc0 hRank0.
set c1 := c0*(3^-1)^+2 in hc hRank.
have hThird : r/3 < r/2.
  have e3 : r/2 = r/3+r/6 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  by rewrite e3 ltrDl divr_gt0 ?ltr0n.
have hd2 := le_lt_trans hd3 hThird.
have [chi [J [K [L [hInf [hChi [hKC [hKM [hK0 [hOne
    [hChiB [hOff [hL hJ]]]]]]]]]]]]] :=
  @giusti_10_3_round_patch_cutoff R n.+1 d0 (r/2) hd2.
have [outer [hOut [hOut1 [hQ [hL2 [hOm [hFz hMod]]]]]]] :=
  @giusti_10_13_lipschitz_half_cube_freeze R n k A1 d0 L1 hd0 hL1 hLip.
pose omega s := L1*Num.sqrt n.+1%:R*s.
have hA1E : A1 (0:X)=Aflat (0:X).
  by apply: hCoef; change (NX (0:X)<d0); rewrite inner_norm0.
have hFreeze s (hs : 0 < s) (hS : s < outer) x (hx : Q s x) : (op (Aflat 0-A1 x)%R <= (omega s)%:E)%E.
  by rewrite -hA1E; exact: (@hFz s hs (ltW hS) x hx).
pose eta := (2:R)^-1.
have hEta : 0 < eta by rewrite /eta invr_gt0 ltr0n.
have hEta1 : eta < 1 by rewrite /eta invf_lt1 ?ltr1n.
have [beta [rho [C0 [C1 [hBeta [hBd [hB2 [hRho [hRO [hC0 [hC1 hEP]]]]]]]]]]] :=
  @giusti_10_57_flat_pure_divergence_endpoints R n k A1 (Aflat (0:X)) hBorel
    c1 M1 eta hc hRank hM1 hEta hEta1 hFrozen outer (L1*Num.sqrt n.+1%:R) omega
    hOut hOut1 hL2 (fun s hs _ => @hOm s hs) hFreeze hMod.
have hRound := @giusti_10_3_round_patch_measurable R n d0.
have hDom := @giusti_10_3_round_patch_interior R n d0.
have hK0' x (hx : K x) : `|x:E| < r/2.
  by rewrite inner_norm_topologyE; exact: @hK0 x hx.
have hRound0 x (hx : fball d0 x) : `|x:E| < r/2.
  by rewrite inner_norm_topologyE; exact: lt_trans hx hd2.
have hKsmall : K `<=` small.
  move=> x hx.
  have e := @euclidean_splitK R n x.
  pose y := @euclidean_split R n x.
  have hy : `|@euclidean_join R n y : E| < r/2 by rewrite /y e; exact: @hK0' x hx.
  exact: (@giusti_8_5_flat_half_ball_coordinates R n r y.1 y.2 hy).1.
have hQhalf s (hs : 0 < s) : Q s `<=` half.
  rewrite -(@giusti_10_20_full_cube_half R n s hs).
  by move=> x [].
have hQp s (hs : 0 < s) (hS : s <= outer) : Q s `<=` patch d0.
  by move=> x hx; split; [exact: (@hQhalf s hs x hx) | exact: (@hQ s hs hS x hx)].
pose Kf := 2*(n.+1%:R*(Num.sqrt n.+1%:R*3)^+2+L^+2).
pose Kg := (n.+1%:R*3*M1)^+2*(2:R)^+n.
pose KT := Kf+Kg.
have hKf : 0 <= Kf.
  exact: mulr_ge0 (ler0n R 2) (addr_ge0 (mulr_ge0 (ler0n R n.+1) (sqr_ge0 _)) (sqr_ge0 _)).
have hKg : 0 <= Kg by rewrite /Kg mulr_ge0 ?sqr_ge0 ?exprn_ge0 ?ler0n.
have hKT := addr_ge0 hKf hKg.
exists rho,beta,(C0*KT),(C1*KT); split=> //; split; first exact: le_trans (ltW hRO) hOut1.
split=> //; split=> //; split=> //; split; first exact: mulr_ge0 hC0 hKT.
split; first exact: mulr_ge0 hC1 hKT.
move=> u F f theta a b f0 a_j b_j vmax hu hF hf hV hFmax hEq ht ha hb hLa hLb.
pose C (u0 : X -> Y) x := chi x*:u0 (chart x).
pose F' x := @giusti_10_1_cutoff_gradient R E H chi (Push F)
  (fun y => hom_comp (@scalar_coefficient_linear_map R Y (u (chart y))) (J y)) x.
have hWhole j : MH nu (fun x => d setT (theta j) x-F x) (b_j j).
  have [hE _] := @elliptic_test_restricted_gradient R n.+1 k ball (theta j) (ht j).
  have hOn := @measure_restrict_almost_everywhere_set R E Leb hLeb ball.
  have hMu := measure_restrict_is_measure hLeb ball.
  split.
  - apply: (@measurable_function_almost_equal R E HT nu hMu _ _ (hb j).1).
    apply: (@measure_almost_equal_total R E HT nu _ _).2.
    apply: (@measure_almost_everywhere_mono R E nu hMu _ _ _ hOn)=> x hx.
    by change (d ball (theta j) x-F x=d setT (theta j) x-F x); rewrite hE.
  apply: (@measure_integral_almost_equal R E nu hMu _ _ _ (hb j).2).
  apply: (@measure_almost_everywhere_mono R E nu hMu _ _ _ hOn)=> x hx.
  exists ((NH (d setT (theta j) x-F x))^+2)%:E.
  by rewrite !real_total_integrand_graph hE.
have [hTest [pa [pb [hPa [hPb [hLpa hLpb]]]]]] :=
  @giusti_10_3_chart_measurable_approximation R n k r hr K hKC (subset_trans hKsmall hStrip) hKM hK0' hStrip
    chi J hInf L hChi hL hChiB hJ hOff u F theta a_j b_j ht ha hWhole hLa hLb.
have [hAV [hBV [aa [bb [ha0 [/andP[haP haB] [hb0 /andP[hbP hbB]]]]]]]] :=
  @giusti_10_3_chart_localised_moment R n k r hr K hKM hK0' hStrip chi J L
    hChi hL hChiB hJ hOff u F a b hu.1 hu.2 hF.1 hF.2.
have hTrace : @giusti_10_32_flat_trace R n k (C u) F'.
  exists (fun j => C (theta j)),aa,bb,pa,pb.
  exact (conj (conj hAV ha0) (conj (conj hBV hb0) (conj hTest (conj hPa (conj hPb (conj hLpa hLpb)))))).
have hPush x (hx : fball d0 x) : F' x=Push F x.
  have [hChi1 hJ0] := @hOne x (ltW hx).
  have eZ : hom_comp (@scalar_coefficient_linear_map R Y (u (chart x))) (J x)=0.
    by apply: hom_ext=> y; rewrite hJ0 hom_compE !hom_zeroE /scalar_coefficient_linear_map /= scale0r.
  by rewrite /F' /giusti_10_1_cutoff_gradient hChi1 scale1r eZ addr0.
have [hFM [bq [hFq hbq]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb half (Q outer)
  (@hQhalf outer hOut) (@giusti_10_7_half_cube_volume R n outer hOut).1 F' bb hBV hb0.
pose flux x := giusti_10_42_divergence_flux (A1 x) (Push f x).
have hEqFlat := @giusti_10_57_ball_flattened_divergence_equation R n k r hr (fball d0)
  hRound hRound0 hDom hStrip (fun _ => A) F f A hLaplace hEq.
have [hDO [hDM _]] := @giusti_10_3_round_half_patch_measure R n d0 hd0.
have eLap G W th : (fun x => elliptic_form_value A (G x) (d W th x)) =
    fun x => dotH (G x) (d W th x).
  by apply: funext=> x; rewrite hLaplace.
have hFL : forall th, is_elliptic_system_test (patch d0) th -> exists z,
    I (mu d0) (fun x => elliptic_form_value (Aflat x) (Push F x) (d (patch d0) th x)) z /\
    I (mu d0) (fun x => elliptic_form_value A (giusti_10_42_divergence_flux (Aflat x) (Push f x))
      (d (patch d0) th x)) z.
  move=> th hTh.
  have [z [haZ hZ]] := hEqFlat th hTh.
  by exists z; split=> //; rewrite eLap.
have hWeak s (hs : 0 < s) (hS : s < outer) phi (hPhi : is_elliptic_system_test (Q s) phi) :
    exists z, I lambda (fun x => elliptic_form_value (A1 x) (F' x) (d setT phi x)) z /\
      I lambda (fun x => dotH (flux x) (d setT phi x)) z.
  have hRe x (hx : Q s x) : fball d0 x := @hQ s hs (ltW hS) x hx.
  have hWL := @giusti_10_57_weak_divergence_equation_restrict R n.+1 k (patch d0) (Q s)
    hDO (@hQp s hs (ltW hS)) (@giusti_10_7_half_cube_volume R n s hs).1
    Aflat (fun _ => A) (Push F) (fun x => giusti_10_42_divergence_flux (Aflat x) (Push f x)) hFL.
  have hFA x (hx : Q s x) : Aflat x=A1 x /\ Push F x=F' x.
    by rewrite (@hCoef x (@hRe x hx)) (@hPush x (@hRe x hx)).
  have hFB x (hx : Q s x) : A=A /\ giusti_10_42_divergence_flux (Aflat x) (Push f x)=flux x.
    by rewrite /flux (@hCoef x (@hRe x hx)).
  have [z [haZ hbZ]] := @giusti_10_57_weak_divergence_equation_extend_test R n.+1 k half (Q s)
    (@hQhalf s hs) (@giusti_10_7_half_cube_volume R n s hs).1 Aflat A1 (fun _ => A) (fun _ => A)
    (Push F) F' (fun x => giusti_10_42_divergence_flux (Aflat x) (Push f x)) flux hFA hFB hWL phi hPhi.
  by exists z; split=> //; rewrite -eLap.
pose B := Kg*vmax^+2.
have hB0 : 0 <= B := mulr_ge0 hKg (sqr_ge0 _).
have hLoad s (hs : 0 < s) (hS : s < outer) : exists q, MH (QM s) flux q /\ q <= B*rate s.
  have [q [hq [hI /andP[_ hQq]]]] := @giusti_10_57_chart_divergence_load_cube_moment
    R n k r hr (fball d0) hRound hRound0 hStrip A1 M1 (ltW hM1) (fun x _ => hBound x) hBorel
    f f0 vmax s hf.1 hf.2 hV hFmax hs (@hQp s hs (ltW hS)).
  exists q; split; first exact (conj hq hI).
  by rewrite (@real_power_natural_exponent R s n.+1 (ltW hs)).
have haN := @total_integral_nonnegative R E nu _ _ (measure_restrict_is_measure hLeb ball)
  (fun x => sqr_ge0 (NY (u x))) hu.2.
have hbN := @total_integral_nonnegative R E nu _ _ (measure_restrict_is_measure hLeb ball)
  (fun x => sqr_ge0 (NH (F x))) hF.2.
rewrite !lee_fin in haN hbN.
have hBudget : bq+B <= KT*(a+b+vmax^+2).
  have haT : a <= a+b+vmax^+2 by rewrite -addrA lerDl addr_ge0 ?sqr_ge0.
  have hbT : b <= a+b+vmax^+2 by rewrite [a+b]addrC -addrA lerDl addr_ge0 ?sqr_ge0.
  have hvT : vmax^+2 <= a+b+vmax^+2 by rewrite lerDr addr_ge0.
  apply: le_trans (lerD (le_trans hbq hbB) (lexx _)) _.
  pose E0 := a+b+vmax^+2.
  pose fconst : R := n.+1%:R*(Num.sqrt n.+1%:R*3)^+2.
  have e0 : KT * E0 = 2 *(fconst*E0+L^+2*E0)+Kg*E0 by rewrite /KT /Kf /fconst; ring.
  rewrite -/E0 e0 -/fconst.
  apply: lerD; last exact: (@ler_wpM2l R Kg hKg _ _ hvT).
  exact: (@ler_wpM2l R 2 (ler0n R 2) _ _ (lerD
    (@ler_wpM2l R _ (mulr_ge0 (ler0n R _) (sqr_ge0 _)) _ _ hbT)
    (@ler_wpM2l R _ (sqr_ge0 _) _ _ haT))).
move=> s hs hS.
have [raw cent] := @hEP (C u) F' flux bq B hTrace (conj hFM hFq) hB0 hWeak hLoad s hs hS.
have hS0 := ltW (lt_trans hS hRO).
have hHere := @measure_restrict_almost_everywhere_set R E Leb hLeb (Q s).
have hPoint x (hx : Q s x) := @hPush x (@hQ s hs hS0 x hx).
have hMeas : M (QM s) HT F' -> M (QM s) HT (Push F).
  move=> hM.
  apply: (@measurable_function_almost_equal R E HT (QM s) (Qhm s) _ _ hM).
  apply: (@measure_almost_equal_total R E HT (QM s) _ _).2.
  apply: (@measure_almost_everywhere_mono R E (QM s) (Qhm s) _ _ _ hHere)=> x hx.
  exact: (@hPoint x hx).
have hMoment (J0 : H) t : I (QM s) (SqH (fun x => F' x-J0)) t ->
    I (QM s) (SqH (fun x => Push F x-J0)) t.
  move=> hI.
  apply: (@measure_integral_almost_equal R E (QM s) (Qhm s) _ _ _ hI).
  apply: (@measure_almost_everywhere_mono R E (QM s) (Qhm s) _ _ _ hHere)=> x hx.
  exists ((NH (Push F x-J0))^+2)%:E.
  by rewrite !real_total_integrand_graph (@hPoint x hx).
have hScale C2 t (hC2 : 0 <= C2) : C2*(bq+B)*real_power s t <= C2*KT*(a+b+vmax^+2)*real_power s t.
  have e0 : C2*KT*(a+b+vmax^+2)=C2*(KT*(a+b+vmax^+2)) by ring.
  rewrite e0.
  exact: (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ (@ler_wpM2l R C2 hC2 _ _ hBudget)).
split.
- have [q [[hq hI] hQq]] := raw.
  exists q; split; last exact: le_trans hQq (@hScale C0 beta hC0).
  split; first exact: hMeas.
  have eZ0 G : SqH (fun x => G x-0)=SqH G by apply: funext=> x; rewrite subr0.
  have hI0 : I (QM s) (SqH (fun x => F' x-0)) q by rewrite eZ0.
  have h0 := @hMoment 0 q hI0.
  by rewrite eZ0 in h0.
have [q [[avg [_ hI]] hQq]] := cent.
exists (build avg),q; split; first exact: hMoment hI.
exact: le_trans hQq (@hScale C1 n.+1%:R hC1).
Qed.
End BoundaryDivergenceChartEndpoints.
