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
  BorelFunctionUP RealMetricBackground RealPower.
From Giusti2003 Require Import BoundaryBallPoleHessian BoundaryVolumeEquationRestriction
  BoundaryMatchingTraceSubtraction BoundaryHalfCube BoundaryHalfCubeCutoff BoundarySquareRestriction
  BoundaryDirichletZeroExtension BoundaryWeakDerivativeRestriction BoundaryHessianFullMoment
  BoundaryGradientCoordinateLtwo DirichletGradientAssembly.
From Giusti2003 Require Import BoundaryBoundedVolumeMoments.
From Giusti2003 Require Import BoundaryLipschitzHalfCubeFreeze.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartCubeData.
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

Theorem giusti_10_13_ball_chart_cube_data :
  exists (d0 outer c M1 L1 L2 K : R) (A1 : X -> S_m H R^o 2) (omega : R -> R),
    0 < d0 /\ d0 <= r/3 /\ 0 < outer /\ outer <= 1 /\ Q outer `<=` fball d0 /\
    0 <= K /\
    (forall x, fball d0 x -> A1 x=Aflat x) /\
    (forall x, (op (A1 x) <= M1%:E)%E) /\
    (forall x y, fball d0 x -> fball d0 y -> (op (A1 y-A1 x)%R <= (L1*NX (y-x))%:E)%E) /\
    (forall P Q0, is_borel_function (fun x : E => (elliptic_form_value (A1 x) P Q0 : real_line_metric R))) /\
    0 <= L1 /\ 0 <= L2 /\
    0 < c /\ 0 < M1 /\ (op (Aflat (0%R:X)) <= M1%:E)%E /\
    (forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value (Aflat (0%R:X)) (rank_one v w) (rank_one v w)) /\
    (forall s, 0 < s -> s < outer -> 0 <= omega s <= L2*real_power s 1) /\
    (forall s, 0 < s -> s < outer -> forall x, Q s x -> (op (Aflat (0%R:X)-A1 x)%R <= (omega s)%:E)%E) /\
    (forall eps, 0 < eps -> exists s0, 0 < s0 /\ forall s, 0 < s -> s < s0 -> (omega s)^+2 <= eps) /\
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
      exists (u' g' : X -> Y) (F' : X -> H) (W : 'I_n.+1 -> 'I_n.+1 -> 'I_k -> X -> R) b0 b1,
        @giusti_10_32_flat_trace R n k u' F' /\
        MH (QM outer) F' b0 /\
        (forall x, Q outer x -> F' x=Push F x) /\
        (forall x, Q outer x -> g' x=g (chart x)) /\
        b0 <= K*(a+b+g0) /\ b1 <= K*(a+b+g0) /\
        (forall s, 0 < s -> s < outer -> forall phi, is_elliptic_system_test (Q s) phi -> exists d0,
          I lambda (fun x => elliptic_form_value (A1 x) (F' x) (d setT phi x)) d0 /\
          I lambda (fun x => dot (g' x) (phi x)) d0) /\
        (forall phi, is_elliptic_system_test (Q outer) phi -> exists v,
          I (QM outer) (fun x => elliptic_form_value (A1 x) (F' x) (d (Q outer) phi x)) v /\
          I (QM outer) (fun x => dot (g' x) (phi x)) v) /\
        (forall s, 0 < s -> s < outer -> exists q, MY (QM s) g' q /\ q <= K*vmax^+2*real_power s n.+1%:R) /\
        (forall i j, lp2 outer (fun x => F' x (e i) j)) /\
        (forall i l j, lp2 outer (W i l j) /\ @has_weak_derivative R n.+1 (Q outer) (Hqi outer) 1%N
          (gt_one_coordinate_multiindex i) (fun x => F' x (e l) j) (W i l j)) /\
        I (QM outer) (fun x => coordSq W x) b1.
Proof.
have [hStrip [hc [hRank [d0 [M1 [L1 [A1 [hd0 [hd3 [hM1 [hL1
    [hFrozen [hCoef [hBound [hBorel [hOsc [hLip hRank1]]]]]]]]]]]]]]]]] :=
  @giusti_10_3_frozen_constant_ball_chart R n k r hr A M0 c0 hM0 hA0 hc0 hRank0.
set c1 := c0*(3^-1)^+2 in hc hRank.
have hThird : r/3 < r/2.
  have e3 : r/2 = r/3+r/6 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  by rewrite e3 ltrDl divr_gt0 ?ltr0n.
have hd2 := le_lt_trans hd3 hThird.
have [rho [C0 [hU [hRho [hR [hC0 hPole]]]]]] :=
  @giusti_10_3_ball_pole_weak_hessian R n k r hr A M0 c0 hM0 hA0 hc0 hRank0.
have [chi [J [K [L [hInf [hChi [hKC [hKM [hK0 [hOne
    [hChiB [hOff [hL hJ]]]]]]]]]]]]] :=
  @giusti_10_3_round_patch_cutoff R n.+1 d0 (r/2) hd2.
pose d1 := Order.min d0 rho.
have hd1 : 0 < d1 by rewrite /d1 lt_min hd0 hRho.
have hdD : d1 <= d0 by rewrite /d1 ge_min lexx.
have hdR : d1 <= rho by rewrite /d1 ge_min lexx orbT.
have hLip' x y (hx : fball d1 x) (hy : fball d1 y) :
    (op (A1 y-A1 x)%R <= (L1*NX (y-x))%:E)%E.
  exact: (@hLip x y (lt_le_trans hx hdD) (lt_le_trans hy hdD)).
have [outer [hOut [hOut1 [hQ [hL2 [hOm [hFz hMod]]]]]]] :=
  @giusti_10_13_lipschitz_half_cube_freeze R n k A1 d1 L1 hd1 hL1 hLip'.
have hQd s (hs : 0 < s) (hS : s <= outer) : Q s `<=` fball d0.
  move=> x hx.
  change (is_true (NX x < d0)).
  have h0 : NX x < d1 := @hQ s hs hS x hx.
  exact: lt_le_trans h0 hdD.
have hQhalf s (hs : 0 < s) : Q s `<=` half.
  rewrite -(@giusti_10_20_full_cube_half R n s hs).
  by move=> x [].
have hQpole : Q outer `<=` patch rho.
  move=> x hx; split; first exact: (@hQhalf outer hOut x hx).
  change (is_true (NX x < rho)).
  have h0 : NX x < d1 := @hQ outer hOut (lexx _) x hx.
  exact: lt_le_trans h0 hdR.
have hRound := @giusti_10_3_round_patch_measurable R n d0.
have hDom := @giusti_10_3_round_patch_interior R n d0.
have hK0' x (hx : K x) : `|x:E| < r/2.
  by rewrite inner_norm_topologyE; exact: @hK0 x hx.
have hKSmall : K `<=` small.
  move=> x hx.
  have e := @euclidean_splitK R n x.
  pose y := @euclidean_split R n x.
  have hy : `|@euclidean_join R n y : E| < r/2 by rewrite /y e; exact: @hK0' x hx.
  exact: (@giusti_8_5_flat_half_ball_coordinates R n r y.1 y.2 hy).1.
have hSK : fball d0 `<=` K.
  move=> x hx; case: (pselect (K x))=> // hBad.
  have h1 := (@hOne x (ltW hx)).1.
  have h0 := (@hOff x hBad).1.
  have h := eq_trans (esym h0) h1.
  by move/eqP: h; rewrite eq_sym oner_eq0.
have hFrozen0 : A1 (0%R:X)=Aflat (0%R:X).
  apply: hCoef.
  by change (NX (0%R:X)<d0); rewrite inner_norm0.
pose L2 := L1*Num.sqrt n.+1%:R.
pose Kf := 2*(((n.+1)%:R*(Num.sqrt n.+1%:R*3)^+2)+L^+2).
pose Kg := (2:R)^+n.
pose Ka := Kf+C0+Kg.
have hKf : 0 <= Kf.
  exact: mulr_ge0 (ler0n R 2) (addr_ge0 (mulr_ge0 (ler0n R n.+1) (sqr_ge0 _)) (sqr_ge0 _)).
have hKg : 0 <= Kg := exprn_ge0 _ (ler0n R 2).
have hKa : 0 <= Ka := addr_ge0 (addr_ge0 hKf hC0) hKg.
exists d0,outer,c1,M1,L1,L2,Ka,A1,(fun s => L2*s).
split=> //; split=> //; split=> //; split=> //.
split; first exact: hQd outer hOut (lexx _).
split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //.
split; first exact hFrozen.
split=> //.
split; first by move=> s hs _; exact: hOm s hs.
split.
- move=> s hs hS.
  by rewrite -hFrozen0; exact: hFz s hs (ltW hS).
split; first exact hMod.
move=> u g F theta a b g0 a_j b_j vmax hu hF hg hVmax hLoad hWeak ht ha hb hLa hLb.
pose C (u0 : X -> Y) x := chi x*:u0 (chart x).
pose Fflat x := @giusti_10_1_cutoff_gradient R E H chi (Push F)
  (fun y => hom_comp (@scalar_coefficient_linear_map R Y (u (chart y))) (J y)) x.
have [hTest [hApprox [hMom hErr]]] :=
  @giusti_10_3_ball_chart_volume_data R n k r hr K hKC (subset_trans hKSmall hStrip) hKM hK0' hStrip
    chi J hInf L hChi hL hChiB hJ hOff (fball d0) (fun _ => A) A1 hRound hDom hSK
    (fun x hx => @hOne x (ltW hx)) (fun x hx => esym (@hCoef x hx))
    u g F theta a b g0 a_j b_j hu.1 hu.2 hF.1 hF.2 hg.1 hg.2 hWeak ht ha hb hLa hLb.
have [aa [bb [pp [hAV [ha0 [haB [hBV [hb0 [hbB [hPV [hp0 hpB]]]]]]]]]]] := hMom.
have [pa [pb [hPa [hPb [hLpa hLpb]]]]] := hErr.
have hTrace : @giusti_10_32_flat_trace R n k (C u) Fflat.
  exists (fun j => C (theta j)),aa,bb,pa,pb.
  exact (conj (conj hAV ha0) (conj (conj hBV hb0) (conj hApprox (conj hPa (conj hPb (conj hLpa hLpb)))))).
have hTransfer x (hx : Q outer x) : Fflat x=Push F x /\ C g x=g (chart x).
  have [hChi1 hJ0] := @hOne x (ltW (@hQd outer hOut (lexx _) x hx)).
  have eZ : hom_comp (@scalar_coefficient_linear_map R Y (u (chart x))) (J x)=0.
    by apply: hom_ext=> y; rewrite hJ0 hom_compE !hom_zeroE /scalar_coefficient_linear_map /= scale0r.
  by rewrite /Fflat /giusti_10_1_cutoff_gradient /C hChi1 !scale1r eZ addr0.
have hQMeas := (@giusti_10_7_half_cube_volume R n outer hOut).1.
have [hFQ [b0 [hF0 hF00]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb half (Q outer)
  (@hQhalf outer hOut) hQMeas Fflat bb hBV hb0.
have [W [hFL [hW [d0I [hd hD]]]]] := @hPole u g F theta a b g0 a_j b_j
  hu.1 hu.2 hF.1 hF.2 hg.1 hg.2 hWeak ht ha hb hLa hLb.
have hd0I : I (mu rho) (fun x => coordSq W x) d0I.
  apply: (measure_integral_graph_equivalent _ hd)=> x y.
  by rewrite !real_total_integrand_graph giusti_10_3_hessian_square_split.
have hG s (hS : s <= outer) : Q s `<=` (half `&` fball d0).
  move=> x hx; split.
  - exact: (@hQhalf outer hOut x (@giusti_10_7_half_cube_nested R n s outer hS x hx)).
  exact: (@hQd outer hOut (lexx _) x (@giusti_10_7_half_cube_nested R n s outer hS x hx)).
have [hPatchD [hPatchM _]] := @giusti_10_3_round_half_patch_measure R n d0 hd0.
have haP := @total_integral_nonnegative R E nu _ _ (measure_restrict_is_measure hLeb ball) (fun x => sqr_ge0 (NY (u x))) hu.2.
have hbP := @total_integral_nonnegative R E nu _ _ (measure_restrict_is_measure hLeb ball) (fun x => sqr_ge0 (NH (F x))) hF.2.
have hpP := @total_integral_nonnegative R E nu _ _ (measure_restrict_is_measure hLeb ball) (fun x => sqr_ge0 (NY (g x))) hg.2.
rewrite !lee_fin in haP hbP hpP.
have hAB0 : 0 <= a+b+g0 := addr_ge0 (addr_ge0 haP hbP) hpP.
have hbK : b0 <= Ka*(a+b+g0).
  apply: le_trans (le_trans hF00 (andP hbB).2) _.
  have hF' : 2*((n.+1)%:R*(Num.sqrt n.+1%:R*3)^+2*b+L^+2*a) <= Kf*(a+b+g0).
    have h1 : b <= a+b+g0 by rewrite [a+b]addrC -addrA lerDl addr_ge0.
    have h2 : a <= a+b+g0 by rewrite -addrA lerDl addr_ge0.
    have eB : Kf*(a+b+g0) = 2*((n.+1)%:R*(Num.sqrt n.+1%:R*3)^+2*(a+b+g0)+L^+2*(a+b+g0)).
      by rewrite /Kf; ring.
    rewrite eB.
    exact: (@ler_wpM2l R 2 (ler0n R 2) _ _ (lerD
      (@ler_wpM2l R _ (mulr_ge0 (ler0n R _) (sqr_ge0 _)) _ _ h1)
      (@ler_wpM2l R _ (sqr_ge0 _) _ _ h2))).
  apply: le_trans hF' (@ler_wpM2r R _ hAB0 _ _ _).
  by rewrite /Ka -addrA lerDl addr_ge0.
have hEq s (hs : 0 < s) (hS : s <= outer) phi (hPhi : is_elliptic_system_test (Q s) phi) :
    exists v, I lambda (fun x => dot (C g x) (phi x)) v /\
      I lambda (fun x => elliptic_form_value (A1 x) (Fflat x) (d setT phi x)) v.
  apply: hTest.
  exact: (@giusti_10_32_test_in_larger_domain R n.+1 k (Q s) (patch d0) (@hG s hS) hPatchD phi hPhi).
have hEqQ := @giusti_10_3_volume_equation_on_test_patch R n.+1 k half (Q outer)
  (@hQhalf outer hOut) hQMeas A1 Fflat (C g) (@hEq outer hOut (lexx _)).
have hCM s (hs : 0 < s) : M (QM s) YT (C g).
  rewrite -(@measure_restrict_nested_subset R E Leb half (Q s) (@hQhalf s hs)).
  exact: (@Federer.RestrictedFunctionMeasurability.measurable_function_for_restricted_measure R E YT lambda VHM (Q s) _ hPV).
have hCMax x : NY (C g x) <= vmax.
  rewrite /C inner_normZ.
  apply: le_trans (@ler_wpM2r R _ (inner_norm_nonnegative hY (g (chart x))) _ _ (hChiB x)) _.
  by rewrite mul1r.
have hLoadQ s (hs : 0 < s) (hS : s < outer) :
    exists q, MY (QM s) (C g) q /\ q <= Ka*vmax^+2*real_power s n.+1%:R.
  have hs1 := le_trans (ltW hS) hOut1.
  have hm0 : 0 < (n.+1%:R : R) by rewrite ltr0n.
  have hM := @hCM s hs.
  have hAE : measure_almost_everywhere (QM s) [set x | NY (C g x) <= vmax].
    apply: (@measure_almost_everywhere_mono R E (QM s) (Qhm s) setT _ _
      (@measure_almost_everywhere_true R E (QM s) (Qhm s)))=> x _.
    exact: hCMax.
  have [q [hq [/andP[_ hqM] _]]] := @giusti_10_63_half_cube_bounded_volume_moments
    R n k (C g) vmax s n.+1%:R hVmax hs hs1 hm0 (lexx _) hM hAE.
  exists q; split; first exact (conj hM hq).
  apply: le_trans hqM _.
  apply: (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _).
  apply: (@ler_wpM2r R _ (sqr_ge0 _) _ _).
  by rewrite /Ka /Kg lerDr addr_ge0.
have hB0 := @total_integral_nonnegative R E (QM outer) _ _ (Qhm outer)
  (fun x => sqr_ge0 (NH (Fflat x))) hF0.
rewrite lee_fin in hB0.
have hFLQ i j : lp2 outer (fun x => Fflat x (e i) j).
  exact: (@giusti_10_3_square_moment_entry_bound R E n.+1 k (QM outer) (Qhm outer)
    Fflat hFQ b0 (Num.sqrt b0) i j (sqrtr_ge0 _) hF0 ltac:(by rewrite sqr_sqrtr)).1.
have hMP := measure_restrict_is_measure hLeb (patch rho).
have hQMeasP := @measure_restrict_measurable R E Leb (patch rho) (Q outer) hQMeas.
have eP := @measure_restrict_nested_subset R E Leb (patch rho) (Q outer) hQpole.
have hWL i l j : lp2 outer (W i l j).
  rewrite -eP.
  exact: (@gt_7_2_restriction_lp_bound R E (mu rho) hMP 2 ltac:(by rewrite ler1n) _ hQMeasP _ (hW i l j).1).1.
have hWD i l j : @has_weak_derivative R n.+1 (Q outer) (Hqi outer) 1%N
    (gt_one_coordinate_multiindex i) (fun x => Fflat x (e l) j) (W i l j).
  have hW0 := @giusti_10_3_weak_derivative_restrict R n.+1 (Q outer) (patch rho) (Hqi outer) hU hQpole
    1%N (gt_one_coordinate_multiindex i) _ _ (hW i l j).2.
  apply: (@giusti_10_3_weak_derivative_almost_agreement R n.+1 (Q outer) (Hqi outer) hQMeas
    1%N (gt_one_coordinate_multiindex i) _ _ _ _ hW0).
  - apply: (@measure_almost_everywhere_mono R E (QM outer) (Qhm outer) _ _ _
      (@measure_restrict_almost_everywhere_set R E Leb hLeb (Q outer)))=> x hx.
    change (Push F x (e l) j = Fflat x (e l) j).
    by rewrite (hTransfer x hx).1.
  apply: (@measure_almost_everywhere_mono R E (QM outer) (Qhm outer) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb (Q outer)))=> x _; reflexivity.
pose cSq x := coordSq W x.
pose cCut := total_scalar_cutoff (Q outer) cSq.
have hCSq x : 0 <= cSq x.
  by apply: sumr_ge0=> i _; apply: sumr_ge0=> l _; apply: sumr_ge0=> j _; exact: sqr_ge0.
have hMB := @measurable_zero_extension R E (Federer.ExtendedRealOrderTopology.extended_real_line R) (mu rho) hMP 0%E (Q outer)
  (real_total_integrand cSq) hQMeasP hd0I.1.
have hCutM : is_measure_measurable_function (mu rho) (real_total_integrand cCut).
  exact: (@measurable_function_graph_equivalent R E _ (mu rho) _ _
    (total_scalar_cutoff_integrand_graph (Q outer) cSq) hMB).
have hDomCut x : `|cCut x| <= cSq x.
  case: (pselect (Q outer x))=> hx.
  - by rewrite /cCut total_scalar_cutoff_on // ger0_norm // hCSq.
  by rewrite /cCut total_scalar_cutoff_off // normr0 hCSq.
have [b1 [hB1 hB1D]] := @real_total_dominated_integral R E (mu rho) hMP cCut cSq d0I hCutM hd0I hDomCut.
have hB1' : I (QM outer) cSq b1.
  rewrite -eP.
  exact: (@restricted_real_integral_cutoff_iff R E (mu rho) hMP (Q outer) cSq b1%:E hQMeasP).2 hB1.
have hB1K : b1 <= Ka*(a+b+g0).
  apply: le_trans (le_trans (le_trans (ler_norm b1) hB1D) hD) _.
  apply: (@ler_wpM2r R _ hAB0 _ _).
  by rewrite /Ka addrAC lerDr addr_ge0.
exists (C u),(C g),Fflat,W,b0,b1.
split; first exact hTrace.
split; first exact (conj hFQ hF0).
split; first by move=> x hx; exact: (hTransfer x hx).1.
split; first by move=> x hx; exact: (hTransfer x hx).2.
split; first exact hbK.
split; first exact hB1K.
split.
- move=> s hs hS phi hpT.
  have [v [hv hV]] := @hEq s hs (ltW hS) phi hpT.
  exists v; exact (conj hV hv).
split; first exact hEqQ.
split; first exact hLoadQ.
split; first exact hFLQ.
split; last exact hB1'.
by move=> i l j; split; [exact: hWL | exact: hWD].
Qed.
End BoundaryChartCubeData.
