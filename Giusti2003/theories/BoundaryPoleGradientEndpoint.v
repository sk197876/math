(** Giusti (2003), section 10.3, the regular boundary argument
    for the gradient estimate in Theorem 10.15. Transfer the
    centred gradient moment from the half-cube to a spherical cap. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerNormTopologyAdapters InnerProductUP NormBoundedLinearTopology
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP NormClassOneUP NormRegularity
  NormHigherCurveDerivativeUP CurrentMapDifferential EllipticSystemForms SymmetricForms SymmetricOperatorNorm EuclideanRankOneInner
  HomCompositionDeterminant EuclideanCoordinateSplit VectorDaniellHypotheses FiniteNormMetricPolish
  ExtendedRealOrderLimit RealErrorOrderLimit RealScalarOrderLimits RealFiniteOrderLimitSum
  EuclideanLebesgueDimensions MeasureUP MeasureFiniteClosure MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  MeasureIntegralAlmostEquality MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasurableAlmostModification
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
From Giusti2003 Require Import BoundaryHessianCentredComparison BoundaryHessianColumnAssembly InteriorHomogeneousComparison.
From Federer Require Import RealPowerSuccessor ClassOneWeakHarmonic CoveringFamilyUP EllipticFiniteTestIntegrals RestrictedFunctionMeasurability
  NormDifferentialLocal NormDifferentialUP RealPowerNaturalHausdorff.
From Giusti2003 Require Import BoundaryActualChartEndpoints BoundaryPoleCompactCoefficients BoundaryPoleCubeGeometry
  BoundaryActualPhysicalHessian BoundaryPhysicalPatchMoments BoundaryHessianMixingMoment BoundaryHessianColumnAssembly InteriorHomogeneousComparison.
From Giusti2003 Require Import BoundaryDivergenceChartEndpoints.
From Giusti2003 Require Import InteriorHomogeneousComparison BoundaryHessianCentredComparison.
From Federer Require Import EuclideanHomCompositionBound RegularityVectorWeakLimit MeasureIntegralComparison PartialExtendedOrderLoci.
From Giusti2003 Require Import BoundaryChartApproximation BallBoundaryChartInverse.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryPoleGradientEndpoint.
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

Local Notation pole := (chart (0:X)).
Local Notation P s := (metric_open_ball pole s `&` metric_open_ball (0:E) r).
Local Notation PM s := (measure_restrict Leb (P s)).
Local Notation PH s := (@giusti_10_13_pole_ball_interiors R n r s).
Local Notation Wsq W L x := (\sum_(i < n.+1) \sum_(l < n.+1) \sum_(j < k) (W i l j x-L i l j)^+2).
Local Notation FSq F L x := (\sum_(i < n.+1) \sum_(j < k) (F i j x-L i j)^+2).
Local Notation J1 := [the finType of ('I_n.+1 * 'I_n.+1 * 'I_k)%type].
Local Notation J2 := [the finType of ('I_n.+1 * 'I_k)%type].
Local Notation J := [the finType of (J1+J2)%type].


Hypothesis hLaplace : forall P Q0, elliptic_form_value A P Q0=dotH P Q0.
Local Notation hD := (@euclidean_hom_inner_productP R n.+1 n.+1).
Local Notation ND := (inner_norm hD).
Theorem giusti_10_57_pole_physical_gradient_endpoint :
  exists rho C, 0 < rho /\ 0 <= C /\
    forall (u : X -> Y) (F f : X -> H) (theta : nat -> X -> Y) a b f0 (a_j b_j : nat -> R) vmax,
      MY nu u a -> MH nu F b -> MH nu f f0 -> 0 <= vmax ->
      (forall x, NH (f x) <= vmax) ->
      (forall phi, is_elliptic_system_test ball phi -> exists s : R,
        I nu (fun x => elliptic_form_value A (F x) (d ball phi x)) s /\
        I nu (fun x => dotH (f x) (d ball phi x)) s) ->
      (forall j, is_elliptic_system_test ball (theta j)) ->
      (forall j, MY nu (fun x => theta j x-u x) (a_j j)) ->
      (forall j, MH nu (fun x => d ball (theta j) x-F x) (b_j j)) ->
      Lim a_j -> Lim b_j ->
      forall s, 0 < s -> s <= rho -> exists L q,
        I (PM s) (Sqr (fun x => F x-L)) q /\ q <= C*(a+b+vmax^+2)*rate s.
Proof.
have [r0 [beta [K0 [K1 [hr0 [hR01 [hBeta [hBetaM [hExp [hK0 [hK1 hEndpoint]]]]]]]]]]] :=
  @giusti_10_57_actual_chart_gradient_endpoints R n k r hr A M0 c0 hM0 hA0 hc0 hRank0 hLaplace.
have hCoef := @giusti_10_13_pole_compact_coefficients R n r hr.
destruct hCoef as (K & Da & B0 & L0 & L1 & hK & hpK & hKS & hStrip & hPatch & hB0 & hL0 & hL1 &
  hAc & hAL & hDiff & hDP & hDL).
pose rho := Order.min (r0/6) (r/9).
have hRho : 0 < rho by rewrite /rho lt_min !divr_gt0 ?ltr0n.
have hR0' : rho <= r0/6 by rewrite /rho ge_min lexx.
have hRr' : rho <= r/9 by rewrite /rho ge_min lexx orbT.
have hRho1 : rho <= 1.
  apply: le_trans hR0' (le_trans _ hR01).
  by rewrite ler_pdivrMr ?ltr0n // -{1}(mulr1 r0) (ler_pM2l hr0) ler1n.
have hsR s (hS : s <= rho) : 3*s < r0.
  have h := @ler_wpM2l R 3 (ler0n R 3) _ _ (le_trans hS hR0').
  have he : 3*(r0/6)=r0/2 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  rewrite he in h.
  apply: le_lt_trans h _.
  by rewrite ltr_pdivrMr ?ltr0n // -{1}(mulr1 r0) (ltr_pM2l hr0) ltr1n.
have hsR3 s (hS : s <= rho) : 3*s <= r/3.
  have h := @ler_wpM2l R 3 (ler0n R 3) _ _ (le_trans hS hRr').
  have he : 3*(r/9)=r/3 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  by rewrite he in h.
have hThird : r/3 < r/2.
  have he : r/2 = r/3+r/6 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  by rewrite he ltrDl divr_gt0 ?ltr0n.
have hGeom s (hs : 0 < s) (hS : s <= rho) := @giusti_10_13_pole_ball_chart_half_cube R n r hr s hs
  (le_lt_trans (@hsR3 s hS) hThird).
have hpS := @hKS pole hpK.
have hDact x (hx : strip x) := @current_map_differential_actual R n.+1 n.+1 strip chart
  (@giusti_8_5_ball_boundary_chart_regular R n r hr) x hx.
have hDp := @giusti_8_5_spherical_differential_hilbert_norm R n r pole (D pole) hr hpS (@hDact pole (@hStrip pole hpS)).
pose C0 : R := n.+1%:R*(Num.sqrt n.+1%:R*3)^+2.
pose C1 := n.+1%:R*(n.+1%:R*L0)^+2.
pose T0 := K1*real_power 3 n.+1%:R.
pose T1 := K0*real_power 3 beta.
pose C := 2*(C0*T0+C1*T1).
have hC0 : 0 <= C0 by rewrite /C0 mulr_ge0 ?sqr_ge0 ?ler0n.
have hC1 : 0 <= C1 by rewrite /C1 mulr_ge0 ?sqr_ge0 ?ler0n.
have hT0 : 0 <= T0 by rewrite /T0 mulr_ge0 ?real_power_nonnegative.
have hT1 : 0 <= T1 by rewrite /T1 mulr_ge0 ?real_power_nonnegative.
have hC : 0 <= C :=
  mulr_ge0 (ler0n R 2) (addr_ge0 (mulr_ge0 hC0 hT0) (mulr_ge0 hC1 hT1)).
have [D0 [hD0 hInv]] := @giusti_8_5_ball_chart_inverse_differential R n r hr.
have hDe x (hx : strip x) : D0 x=D x.
  symmetry; exact: (@current_map_differential_unique R n.+1 n.+1 strip chart x (D0 x) (norm_class_one_differential hD0 hx)).
have hBack x (hx : strip x) : cancel (D x) (D (chart x)).
  have hC0x := @giusti_8_5_ball_boundary_chart_strip R n r x hx.
  rewrite -(@hDe x hx) -(@hDe (chart x) hC0x).
  exact: (@hInv x hx).1.
exists rho,C; split=> //; split=> //.
move=> u F f theta a b f0 a_j b_j vmax hu hF hf hV hFmax hEq ht ha hb hLa hLb s hs hS.
have hs3 : 0 < 3*s by rewrite mulr_gt0 ?ltr0n.
have [[q0 [[hq0m hq0] hQ0]] [J0 [q1 [hq1 hQ1]]]] :=
  @hEndpoint u F f theta a b f0 a_j b_j vmax hu hF hf hV hFmax hEq ht ha hb hLa hLb (3*s) hs3 (@hsR s hS).
have [hPM [hPS [_ hPQ]]] := @hGeom s hs hS.
pose G x := Push F (chart x).
have hGm := @giusti_10_39_shifted_column_measurable R E n.+1 k (QM (3*s)) (Qhm (3*s)) (Push F) J0 hq0m.
have [t0 [ht0 htQB]] := @giusti_10_13_physical_patch_gradient_moment R n k r hr (P s) (Q (3*s))
  hPS hPM hPQ (fun x => Push F x-J0) q1 hGm hq1.
have [t1 [ht1 htQ]] := @giusti_10_13_physical_patch_gradient_moment R n k r hr (P s) (Q (3*s))
  hPS hPM hPQ (Push F) q0 hq0m hq0.
pose J := hom_comp J0 (D pole).
pose dh x := 2*(C0*(NH (G x-J0))^+2+(C1*s^+2)*(NH (G x))^+2).
have hMu := measure_restrict_is_measure hLeb (P s).
have hDh := @real_total_integral_add R E (PM s) hMu _ _ _ _
  (@real_total_integral_scale R E (PM s) hMu _ _ C0 ht0)
  (@real_total_integral_scale R E (PM s) hMu _ _ (C1*s^+2) ht1).
have hDh0 : I (PM s) dh (2*(C0*t0+C1*s^+2*t1)).
  exact: (@real_total_integral_scale R E (PM s) hMu _ _ 2 hDh).
have hPS0 : P s `<=` ball.
  move=> x hx.
  have eU : ball = metric_open_ball (0:E) r.
    apply/seteqP; split=> y; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0 inner_norm_topologyE.
  by rewrite eU; exact: hx.2.
have [hFm _] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb ball (P s) hPS0 hPM F b hF.1 hF.2.
have hFJm := @giusti_10_39_shifted_column_measurable R E n.+1 k (PM s) hMu F J hFm.
have hMeas := (@elliptic_total_l2_squared_integral R E (PM s) H dotH hH (fun x => F x-J) hMu hFJm).1.
have hDom : measure_almost_everywhere (PM s)
    (partial_extended_le_locus (real_total_integrand (Sqr (fun x => F x-J))) (real_total_integrand dh)).
  apply: (@measure_almost_everywhere_mono R E (PM s) hMu (P s) _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb (P s)))=> x hx.
  have hxK := @hPatch s hs (@hsR3 s hS) x hx.
  have hxD := @hStrip x (@hKS x hxK).
  have hxN : NX (x-pole) <= s.
    move: hx.1.
    rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
    exact: ltW.
  have eF : F x=hom_comp (G x) (D x).
    apply: hom_ext=> v.
    by rewrite /G /giusti_8_5_chart_gradient !hom_compE giusti_8_5_ball_boundary_chart_involutive (hBack x hxD).
  have hCoord l q : `|(D x-D pole) (e l) q| <= L0*s.
    rewrite giusti_10_32_hom_difference_entry.
    exact: le_trans (@hAL l q x pole hxK hpK) (@ler_wpM2l R L0 hL0 _ _ hxN).
  have hDiff2 : ND (D x-D pole)^+2 <= (n.+1%:R*(L0*s))^+2.
    rewrite elliptic_hom_norm_square.
    have hSq l q : ((D x-D pole) (e l) q)^+2 <= (L0*s)^+2.
      have hh : `|(D x-D pole) (e l) q|^+2 <= (L0*s)^+2.
        by rewrite (ler_sqr (normr_ge0 _) (mulr_ge0 hL0 (ltW hs))); exact: hCoord.
      by rewrite -normrX (ger0_norm (sqr_ge0 _)) in hh.
    have h : (\sum_(l < n.+1) \sum_(q < n.+1) ((D x-D pole) (e l) q)^+2) <=
        (\sum_(l < n.+1) \sum_(q < n.+1) (L0*s)^+2).
      apply: ler_sum=> l _; apply: ler_sum=> q _; exact: hSq.
    apply: le_trans h _.
    rewrite !sumr_const !card_ord -[(L0*s)^+2 *+ n.+1]mulr_natr
      -[((L0*s)^+2*n.+1%:R) *+ n.+1]mulr_natr.
    have e : (L0*s)^+2 * n.+1%:R * n.+1%:R = (n.+1%:R*(L0*s))^+2 by ring.
    by rewrite e.
  pose A1 := hom_comp (G x-J0) (D pole).
  pose A2 := hom_comp (G x) (D x-D pole).
  have eA : F x-J=A1+A2.
    rewrite eF /J /A1 /A2.
    apply: hom_ext=> v.
    change (G x (D x v)-J0 (D pole v) =
      (G x (D pole v)-J0 (D pole v)) + hom_as_linear (G x) (D x v-D pole v)).
    by rewrite linearB /= [RHS]addrC addrA subrK.
  have hComp (P : H) (Q0 : Hom X X) :
      (NH (hom_comp P Q0))^+2 <= n.+1%:R*(NH P)^+2*(ND Q0)^+2.
    have h := @euclidean_composition_hilbert_bound R n.+1 n.+1 k P Q0.
    have hR : 0 <= Num.sqrt n.+1%:R*(NH P*ND Q0) :=
      mulr_ge0 (sqrtr_ge0 _) (mulr_ge0 (inner_norm_nonnegative hH P) (inner_norm_nonnegative hD Q0)).
    have hR' : (NH (hom_comp P Q0))^+2 <= (Num.sqrt n.+1%:R*(NH P*ND Q0))^+2.
      by rewrite (ler_sqr (inner_norm_nonnegative hH _) hR).
    by move: hR'; rewrite !exprMn sqr_sqrtr ?ler0n // mulrA.
  have hA1 : (NH A1)^+2 <= C0*(NH (G x-J0))^+2.
    apply: le_trans (hComp _ _) _.
    have e : C0*(NH (G x-J0))^+2 = n.+1%:R*(NH (G x-J0))^+2*(Num.sqrt n.+1%:R*3)^+2
      by rewrite /C0; ring.
    rewrite e.
    have hSq : (ND (D pole))^+2 <= (Num.sqrt n.+1%:R*3)^+2.
      by rewrite (ler_sqr (inner_norm_nonnegative hD _) (mulr_ge0 (sqrtr_ge0 _) (ler0n R 3))).
    exact: (@ler_wpM2l R _ (mulr_ge0 (ler0n R _) (sqr_ge0 _)) _ _ hSq).
  have hA2 : (NH A2)^+2 <= C1*s^+2*(NH (G x))^+2.
    apply: le_trans (hComp _ _) _.
    have eq1 : C1*s^+2*(NH (G x))^+2=n.+1%:R*(NH (G x))^+2*(n.+1%:R*(L0*s))^+2
      by rewrite /C1; ring.
    rewrite eq1.
    exact: (@ler_wpM2l R _ (mulr_ge0 (ler0n R _) (sqr_ge0 _)) _ _ hDiff2).
  have h0 : (NH (A1+A2))^+2 <= 2*((NH A1)^+2+(NH A2)^+2).
    have hh := real_seminorm_triangle GH.1 A1 A2.
    have hAB := addr_ge0 (inner_norm_nonnegative hH A1) (inner_norm_nonnegative hH A2).
    have h1 : (NH (A1+A2))^+2 <= (NH A1+NH A2)^+2.
      by rewrite (ler_sqr (inner_norm_nonnegative hH _) hAB).
    apply: le_trans h1 _.
    rewrite -subr_ge0.
    have eSq : 2*((NH A1)^+2+(NH A2)^+2)-(NH A1+NH A2)^+2=(NH A1-NH A2)^+2 by ring.
    by rewrite eSq sqr_ge0.
  exists ((NH (F x-J))^+2)%:E,(dh x)%:E; rewrite !real_total_integrand_graph lee_fin.
  split=> //; split=> //.
  rewrite eA; exact: le_trans h0 (@ler_wpM2l R 2 (ler0n R 2) _ _ (lerD hA1 hA2)).
have [q [v [hQ [hVI hQq]]]] := @measurable_integral_comparison R E (PM s) hMu _ _
  hMeas hDh0.1 hDom (or_introl (ex_intro _ _ (conj hDh0 (ltry _)))).
(* The finite comparison supplies the actual moment in the conclusion. *)
have h0 := @total_integral_nonnegative R E (PM s) _ _ hMu (fun x => sqr_ge0 _) hQ.
have hQe := measure_integral_unique hVI hDh0.
rewrite hQe in hQq.
have hFin : q \is a fin_num by rewrite ge0_fin_numE //; exact: le_lt_trans hQq (ltry _).
pose q' := fine q.
have eqQ : q=q'%:E by rewrite /q' fineK.
exists J,q'; split; first by rewrite -eqQ.
have hBound := hQq; rewrite eqQ lee_fin in hBound.
apply: le_trans hBound _.
pose E0 := a+b+vmax^+2.
have haN := @total_integral_nonnegative R E nu _ _ (measure_restrict_is_measure hLeb ball)
  (fun x => sqr_ge0 (NY (u x))) hu.2.
have hbN := @total_integral_nonnegative R E nu _ _ (measure_restrict_is_measure hLeb ball)
  (fun x => sqr_ge0 (NH (F x))) hF.2.
rewrite !lee_fin in haN hbN.
have hE0 : 0 <= E0 := addr_ge0 (addr_ge0 haN hbN) (sqr_ge0 _).
have ht0B : t0 <= T0*E0*rate s.
  have e : K1*E0*rate (3*s)=T0*E0*rate s.
    rewrite real_power_product ?ler0n ?ltW // /T0; ring.
  rewrite -e; exact: le_trans htQB hQ1.
have ht1B : t1 <= T1*E0*real_power s beta.
  have e : K0*E0*real_power (3*s) beta=T1*E0*real_power s beta.
    rewrite real_power_product ?ler0n ?ltW // /T1; ring.
  rewrite -e; exact: le_trans htQ hQ0.
have hExp0 : s^+2*real_power s beta <= rate s.
  have eP : s^+2*real_power s beta=real_power s (beta+2).
    rewrite -(@real_power_natural_exponent R s 2 (ltW hs)) -real_power_add_exponents_positive //.
    by rewrite addrC.
  rewrite eP.
  exact: (@real_power_exponent_order_below_one R s n.+1%:R (beta+2) (ltW hs)
    (le_trans hS hRho1) (ltr0n _ _) hExp).
have eC : C*E0*rate s = 2*(C0*(T0*E0*rate s)+C1*(T1*E0*rate s)).
  rewrite /C; ring.
rewrite eC.
apply: (@ler_wpM2l R 2 (ler0n R 2)).
apply: lerD; first exact: (@ler_wpM2l R C0 hC0 _ _ ht0B).
apply: le_trans (@ler_wpM2l R _ (mulr_ge0 hC1 (sqr_ge0 s)) _ _ ht1B) _.
have eR : C1*s^+2*(T1*E0*real_power s beta)=C1*(T1*E0*(s^+2*real_power s beta)) by ring.
rewrite eR.
exact: (@ler_wpM2l R C1 hC1 _ _ (@ler_wpM2l R _ (mulr_ge0 hT1 hE0) _ _ hExp0)).
Qed.
End BoundaryPoleGradientEndpoint.
