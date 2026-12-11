(** Giusti (2003), section 8.5 and Theorem 10.3, (10.12).
    Apply the local volume Hessian estimate at the pole of a physical
    ball. Both cutoffs and the coefficient domain depend only on the
    chart, the bound for the original form, and its Legendre constant. *)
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
  RestrictedTotalLone TotalScalarCutoff VectorDaniellPairingMeasurability RadialHolderExtensionPolar.
From Federer Require Import TotalScalarLpUP NormRegularityOperations GradientKernelConvolution
  EllipticLegendreSufficiency.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryHalfBall BallBoundaryChartRegularity BallBoundaryChartLipschitz
  BoundaryChartEnergyIntegral BoundaryPrincipalEnergy BoundaryQuotientComponentBound BoundarySquareRestriction
  BoundaryNormalSecondEstimate.
From Giusti2003 Require Import BoundaryBallChartVolumeData BoundaryChartFrozenDomain
  BoundaryRoundPatchCutoff BoundaryRoundPatchMeasure BoundaryWeakDerivativeAgreement BoundaryChartZeroTraceTest.
From Giusti2003 Require Import BoundaryLocalisedVolumeHessian.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryBallPoleHessian.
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

Theorem giusti_10_3_ball_pole_weak_hessian :
  exists (rho C : R) (hPatch : forall x, patch rho x -> norm_domain_interior NX (patch rho) x),
    0 < rho /\ rho < r/2 /\ 0 <= C /\
    forall (u g : X -> Y) (F : X -> H) (theta : nat -> X -> Y) a b g0 (a_j b_j : nat -> R),
      M nu YT u -> I nu (SqY u) a -> M nu HT F -> I nu (SqH F) b ->
      M nu YT g -> I nu (SqY g) g0 ->
      (forall phi, is_elliptic_system_test ball phi -> exists s : R,
        I nu (fun x => elliptic_form_value A (F x) (d ball phi x)) s /\
        I nu (fun x => dot (g x) (phi x)) s) ->
      (forall j, is_elliptic_system_test ball (theta j)) ->
      (forall j, M nu YT (fun x => theta j x-u x) /\ I nu (SqY (fun x => theta j x-u x)) (a_j j)) ->
      (forall j, M nu HT (fun x => d ball (theta j) x-F x) /\
        I nu (SqH (fun x => d ball (theta j) x-F x)) (b_j j)) ->
      Lim a_j -> Lim b_j ->
      exists W : 'I_n.+1 -> 'I_n.+1 -> 'I_k -> X -> R,
        (forall i j, LP rho (fun x => Push F x (e i) j)) /\
        (forall i l j, LP rho (W i l j) /\ @has_weak_derivative R n.+1 (patch rho) hPatch 1%N
          (gt_one_coordinate_multiindex i) (fun x => Push F x (e l) j) (W i l j)) /\
        exists B, I (mu rho) (fun x => QT W x+(NY ((T W) ord0 ord0 x))^+2) B /\
          B <= C*(a+b+g0).
Proof.
have [hStrip [hc [hRank [d0 [M1 [L1 [A1 [hd0 [hd3 [hM1 [hL1
    [hFrozen [hCoef [hBound [hBorel [hOsc [hLip hRank1]]]]]]]]]]]]]]]]] :=
  @giusti_10_3_frozen_constant_ball_chart R n k r hr A M0 c0 hM0 hA0 hc0 hRank0.
have hThird : r/3 < r/2.
  have e3 : r/2 = r/3+r/6 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  by rewrite e3 ltrDl divr_gt0 ?ltr0n.
have hd2 := le_lt_trans hd3 hThird.
have [chi [J [K [L [hInf [hChi [hKC [hKM [hK0 [hOne
    [hChiB [hOff [hL hJ]]]]]]]]]]]]] :=
  @giusti_10_3_round_patch_cutoff R n.+1 d0 (r/2) hd2.
pose rho := d0/2.
have hRho : 0 < rho by rewrite /rho divr_gt0 ?ltr0n.
have hRhoD : rho < d0 by rewrite /rho ltr_pdivrMr ?ltr0n // mulrDr !mulr1 ltrDl.
have hRhoR := lt_trans hRhoD hd2.
have [eta [E0 [S [L0 [hEtaInf [hEta [hSC [hSM [hSD [hPlateau
    [hEtaB [hEtaOff [hL0 hE0]]]]]]]]]]]]] :=
  @giusti_10_3_round_patch_cutoff R n.+1 rho d0 hRhoD.
have [hU [hUM [mass [hm0 hmE]]]] := @giusti_10_3_round_half_patch_measure R n rho hRho.
have hDom := @giusti_10_3_round_patch_interior R n d0.
have hDM := @giusti_10_3_round_patch_measurable R n d0.
have hHalf := @giusti_10_3_half_space_measurable R n.
have hK0' x (hx : K x) : `|x:E| < r/2.
  by rewrite inner_norm_topologyE; exact: @hK0 x hx.
have hKSmall : K `<=` small.
  move=> x hx.
  have hB := @hK0' x hx.
  have eX := @euclidean_splitK R n x.
  pose y := @euclidean_split R n x.
  have hP : `|@euclidean_join R n y : E| < r/2 by rewrite /y eX.
  exact: (@giusti_8_5_flat_half_ball_coordinates R n r y.1 y.2 hP).1.
have hSK : fball d0 `<=` K.
  move=> x hx; case: (pselect (K x))=> // hBad.
  have h1 := (@hOne x (ltW hx)).1.
  have h0 := (@hOff x hBad).1.
  have h := eq_trans (esym h0) h1.
  by move/eqP: h; rewrite eq_sym oner_eq0.
have hOpenEta : norm_class_all_orders GX GS half eta.
  move=> j; exact: (@norm_class_open_restriction R X R^o NX NS GX GS setT half eta j
    (fun _ _ => Logic.I) (@giusti_8_5_flat_half_space_interior R n) (hEtaInf j)).
have hSepV := @finite_norm_metric_separable R Y NY GY k (@coordinate_basis R k) (@coordinate_basisP R k).
have hBasis := @hom_rank_one_baseP R X Y n.+1 k e (@coordinate_basisP R n.+1)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSepH := @finite_norm_metric_separable R H NH GH _ _ hBasis.
pose c := c0*(3^-1)^+2.
pose alpha := c/2.
pose C1 := 2*((2*M1+1)/alpha+1).
pose C2 := 2*((alpha+1)/alpha^+2).
pose P := C1*L0^+2+3*C2*L1^+2.
pose Q := 3*C2.
pose zcount : R := ((n*n.+1*k)%N)%:R.
pose K0 : R := (n.+1)%:R * (Num.sqrt (n.+1)%:R*3)^+2.
pose H0 := 1+2*(K0+L^+2).
pose T0 := zcount*(P+Q)*H0.
pose C := 2*T0+(c^-1)^+2*(3*(k%:R)^+2*(H0+(Dcount*L1)^+2*H0+(Wcount*M1)^+2*(2*T0))).
have hAlpha : 0 < alpha by rewrite /alpha divr_gt0 ?ltr0n.
have hC1 : 0 <= C1.
  exact: mulr_ge0 (ler0n R 2) (addr_ge0 (divr_ge0 (addr_ge0 (mulr_ge0 (ler0n R 2) (ltW hM1)) ler01)
      (ltW hAlpha)) ler01).
have hC2 : 0 <= C2.
  exact: mulr_ge0 (ler0n R 2) (divr_ge0 (addr_ge0 (ltW hAlpha) ler01) (sqr_ge0 _)).
have hQ : 0 <= Q := mulr_ge0 (ler0n R 3) hC2.
have hP : 0 <= P := addr_ge0 (mulr_ge0 hC1 (sqr_ge0 L0)) (mulr_ge0 hQ (sqr_ge0 L1)).
have hK : 0 <= K0 := mulr_ge0 (ler0n R _) (sqr_ge0 _).
have hH0 : 0 <= H0 := addr_ge0 ler01 (mulr_ge0 (ler0n R 2) (addr_ge0 hK (sqr_ge0 L))).
have hT : 0 <= T0 := mulr_ge0 (mulr_ge0 (ler0n R _) (addr_ge0 hP hQ)) hH0.
have hC : 0 <= C.
  apply: addr_ge0 (mulr_ge0 (ler0n R 2) hT) _.
  apply: mulr_ge0 (sqr_ge0 _) _.
  apply: mulr_ge0 (mulr_ge0 (ler0n R 3) (sqr_ge0 _)) _.
  exact: addr_ge0 (addr_ge0 hH0 (mulr_ge0 (sqr_ge0 _) hH0))
    (mulr_ge0 (sqr_ge0 _) (mulr_ge0 (ler0n R 2) hT)).
exists rho,C,hU; split=> //; split=> //; split=> //.
move=> u g F theta a b g0 a_j b_j hu hau hF hbf hg hgg hWeak hSmooth hAE hDE hLA hLB.
pose chiU (v : X -> Y) x := chi x*:v (chart x).
pose Fflat x := @giusti_10_1_cutoff_gradient R E H chi (Push F)
  (fun y => hom_comp (@scalar_coefficient_linear_map R Y (u (chart y))) (J y)) x.
have [hTest [hApprox [hMom hErr]]] :=
  @giusti_10_3_ball_chart_volume_data R n k r hr K hKC (subset_trans hKSmall hStrip) hKM hK0' hStrip
    chi J hInf L hChi hL hChiB hJ hOff (fball d0) (fun _ => A) A1 hDM hDom hSK
    (fun x hx => @hOne x (ltW hx)) (fun x hx => esym (@hCoef x hx))
    u g F theta a b g0 a_j b_j hu hau hF hbf hg hgg hWeak hSmooth hAE hDE hLA hLB.
have [aa [bb [pp [hAV [ha0 [haB [hBV [hb0 [hbB [hPV [hp0 hpB]]]]]]]]]]] := hMom.
have [pa [pb [hPa [hPb [hLpa hLpb]]]]] := hErr.
have hUP : patch rho `<=` patch d0.
  by move=> x [hx hB]; split=> //; exact: lt_trans hB hRhoD.
have hSD' : S `<=` fball d0 := @hSD.
have [W [hW [B [hI hB0]]]] := @giusti_10_3_localised_volume_hessian R n k hHalf hSepV hSepH
  eta E0 L0 hEta hOpenEta hL0 hEtaB hE0 (fball d0) S hDom hSC hSD' hEtaOff
  A1 (chiU u) (chiU g) Fflat M1 L1 (Aflat 0) c hBorel hM1 hBound hc hFrozen hRank hLip hOsc hTest
  (patch rho) hU hUM hUP (fun x hx => (@hPlateau x (ltW hx.2)).1) mass hm0 hmE
  (fun x hx => @hRank1 x (@hUP x hx).2)
  (fun j => chiU (theta j)) aa bb pp pa pb hL1 hApprox (conj hAV ha0) (conj hBV hb0) (conj hPV hp0)
  hPa hPb hLpa hLpb.
have hFflat x (hx : patch rho x) : Fflat x = Push F x.
  have [h1 h0] := @hOne x (ltW (@hUP x hx).2).
  have eZ : hom_comp (@scalar_coefficient_linear_map R Y (u (chart x))) (J x) = 0.
    by apply: hom_ext=> y; rewrite h0 hom_compE !hom_zeroE /scalar_coefficient_linear_map /= scale0r.
  by rewrite /Fflat /giusti_10_1_cutoff_gradient h1 eZ scale1r addr0.
have hMass := @measure_restrict_is_measure R E Leb hLeb (patch rho).
have hOnlyPatch := @measure_restrict_almost_everywhere_set R E Leb hLeb (patch rho).
have hUH : patch rho `<=` half by move=> x [].
have [hF0 [f0 [hF2 _]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb
  hLeb half (patch rho) hUH hUM Fflat bb hBV hb0.
have hEFFF : measure_almost_equal (mu rho) (partial_function_total (Fflat : E -> HT))
    (partial_function_total (Push F : E -> HT)).
  apply: (@measure_almost_equal_total R E HT (mu rho) _ _).2.
  apply: (@measure_almost_everywhere_mono R E (mu rho) hMass _ _ _ hOnlyPatch)=> x hx.
  exact: @hFflat x hx.
have hMF := @measurable_function_almost_equal R E HT (mu rho) hMass _ _ hF0 hEFFF.
have hf : I (mu rho) (SqH (Push F)) f0.
  apply: (@measure_integral_almost_equal R E (mu rho) hMass _ _ _ hF2).
  apply: (@measure_almost_everywhere_mono R E (mu rho) hMass _ _ _ hOnlyPatch)=> x hx.
  exists (((NH (Push F x))^+2)%:E); rewrite !real_total_integrand_graph.
  by rewrite hFflat.
have hf0 := @total_integral_nonnegative R E (mu rho) _ _ hMass (fun x => sqr_ge0 (NH (Push F x))) hf.
have hfPos : 0 <= f0 by move: hf0; rewrite lee_fin.
exists W; split.
- move=> i j.
  exact: (@giusti_10_3_square_moment_entry_bound R E n.+1 k (mu rho) hMass (Push F) hMF f0 (Num.sqrt f0)
    i j (sqrtr_ge0 _) hf ltac:(by rewrite sqr_sqrtr)).1.
split.
- move=> i l j; split; first exact (hW i l j).1.
  apply: (@giusti_10_3_weak_derivative_almost_agreement R n.+1 (patch rho) hU hUM
    1%N (gt_one_coordinate_multiindex i) (fun x => Fflat x (e l) j) (fun x => Push F x (e l) j)
    (W i l j) (W i l j) (hW i l j).2).
  + apply: (@measure_almost_everywhere_mono R E (mu rho) hMass _ _ _ hOnlyPatch)=> x hx.
    change (Fflat x (e l) j = Push F x (e l) j).
    by rewrite (@hFflat x hx).
  apply: (@measure_almost_everywhere_mono R E (mu rho) hMass _ _ _ hOnlyPatch)=> x _; reflexivity.
exists B; split=> //.
have nonneg (V : lmodType R) (dot0 : V -> V -> R) (hV : is_inner_product dot0) (f : E -> V) s :
    I nu (fun x => (inner_norm hV (f x))^+2) s -> 0 <= s.
  move=> hs.
  have h := @total_integral_nonnegative R E nu _ _ (measure_restrict_is_measure hLeb ball)
    (fun x => sqr_ge0 (inner_norm hV (f x))) hs.
  by rewrite lee_fin in h.
have ha := nonneg Y dot hY u a hau.
have hb := nonneg H dotH hH F b hbf.
have hgpos := nonneg Y dot hY g g0 hgg.
pose sum := a+b+g0.
have hSum : 0 <= sum := addr_ge0 (addr_ge0 ha hb) hgpos.
have hAs : a <= sum by rewrite /sum -addrA lerDl addr_ge0.
have hBs : b <= sum by rewrite /sum [a+b]addrC -addrA lerDl addr_ge0.
have hGs : g0 <= sum by rewrite /sum lerDr addr_ge0.
have hG0 : pp <= H0*sum.
  apply: le_trans (andP hpB).2 _.
  rewrite /H0 mulrDl mul1r.
  apply: le_trans hGs _.
  by rewrite lerDl mulr_ge0 ?mulr_ge0 ?addr_ge0 ?sqr_ge0 ?ler0n.
have hDG : bb <= H0*sum.
  have h0 := (andP hbB).2.
  have h1 := lerD (@ler_wpM2l R K0 hK _ _ hBs) (@ler_wpM2l R (L^+2) (sqr_ge0 _) _ _ hAs).
  have h2 := @ler_wpM2l R 2 (ler0n R 2) _ _ h1.
  have e0 : H0*sum = sum+2*(K0*sum+L^+2*sum) by rewrite /H0; ring.
  have h3 : 2*(K0*sum+L^+2*sum) <= H0*sum by rewrite e0 lerDr.
  exact: le_trans h0 (le_trans h2 h3).
have hhT : zcount*(P*bb+Q*pp) <= T0*sum.
  have eR : T0*sum = zcount*(P*(H0*sum)+Q*(H0*sum)) by rewrite /T0; ring.
  rewrite eR.
  apply: ler_wpM2l; first exact: ler0n.
  exact: lerD (@ler_wpM2l R P hP _ _ hDG) (@ler_wpM2l R Q hQ _ _ hG0).
apply: le_trans hB0 _.
change (2*(zcount*(P*bb+Q*pp)) +
  (c^-1)^+2*(3*(k%:R)^+2*(pp+(Dcount*L1)^+2*bb+(Wcount*M1)^+2*(2*(zcount*(P*bb+Q*pp))))) <= C*sum).
have eC : C*sum = 2*(T0*sum)+(c^-1)^+2*(3*(k%:R)^+2*
  (H0*sum+(Dcount*L1)^+2*(H0*sum)+(Wcount*M1)^+2*(2*(T0*sum)))) by rewrite /C; ring.
rewrite eC.
have hh2 := @ler_wpM2l R 2 (ler0n R 2) _ _ hhT.
apply: lerD (le_trans hh2 (lexx _)) _.
apply: ler_wpM2l; first exact: sqr_ge0.
apply: (@ler_wpM2l R (3*(k%:R)^+2) (mulr_ge0 (ler0n R 3) (sqr_ge0 _))).
exact: lerD (lerD hG0 (@ler_wpM2l R ((Dcount*L1)^+2) (sqr_ge0 _) _ _ hDG))
  (@ler_wpM2l R ((Wcount*M1)^+2) (sqr_ge0 _) _ _ hh2).
Qed.
End BoundaryBallPoleHessian.
