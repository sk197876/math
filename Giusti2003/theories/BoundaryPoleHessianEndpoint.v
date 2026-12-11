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
From Giusti2003 Require Import BoundaryHessianCentredComparison BoundaryHessianColumnAssembly InteriorHomogeneousComparison.
From Federer Require Import RealPowerSuccessor ClassOneWeakHarmonic CoveringFamilyUP EllipticFiniteTestIntegrals RestrictedFunctionMeasurability
  NormDifferentialLocal NormDifferentialUP RealPowerNaturalHausdorff.
From Giusti2003 Require Import BoundaryActualChartEndpoints BoundaryPoleCompactCoefficients BoundaryPoleCubeGeometry
  BoundaryActualPhysicalHessian BoundaryPhysicalPatchMoments BoundaryHessianMixingMoment BoundaryHessianColumnAssembly InteriorHomogeneousComparison.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryPoleHessianEndpoint.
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

Theorem giusti_10_13_pole_physical_hessian_endpoint :
  exists rho C, 0 < rho /\ 0 <= C /\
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
      exists V : 'I_n.+1 -> 'I_n.+1 -> 'I_k -> X -> R,
        (forall i l j, total_scalar_lp (PM rho) (2:R)%:E (V i l j) /\
          @has_weak_derivative R n.+1 (P rho) (PH rho) 1%N
            (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) (V i l j)) /\
        forall s, 0 < s -> s <= rho ->
          exists L q, I (PM s) (fun x => Wsq V L x) q /\ q <= C*E0*rate s.
Proof.
have hChart := @giusti_10_13_ball_actual_chart_endpoints R n k r hr A M0 c0 hM0 hA0 hc0 hRank0.
destruct hChart as (outer & r0 & beta & K0 & K1 & K2 & K3 &
  hr0 & hR0 & hOut1 & hBeta & hBetaM & hExp & hK0 & hK1 & hK2 & hK3 & hEndpoint).
have hCoef := @giusti_10_13_pole_compact_coefficients R n r hr.
destruct hCoef as (K & Da & B0 & L0 & L1 & hK & hpK & hKS & hStrip & hPatch & hB0 & hL0 & hL1 &
  hAc & hAL & hDiff & hDP & hDL).
pose rho := Order.min (r0/6) (r/9).
have hRho : 0 < rho by rewrite /rho lt_min !divr_gt0 ?ltr0n.
have hR0' : rho <= r0/6 by rewrite /rho ge_min lexx.
have hRr' : rho <= r/9 by rewrite /rho ge_min lexx orbT.
have hRho1 : rho <= 1.
  apply: le_trans hR0' (le_trans _ (le_trans (ltW hR0) hOut1)).
  by rewrite ler_pdivrMr ?ltr0n // -{1}(mulr1 r0) (ler_pM2l hr0) ler1n.
have hsR s (hS : s <= rho) : 3*s < r0.
  have h := @ler_wpM2l R 3 (ler0n R 3) _ _ (le_trans hS hR0').
  have he : 3*(r0/6)=r0/2 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  rewrite he in h.
  apply: le_lt_trans h _.
  by rewrite ltr_pdivrMr ?ltr0n // mulrDr !mulr1 ltrDl.
have hsR3 s (hS : s <= rho) : 3*s <= r/3.
  have h := @ler_wpM2l R 3 (ler0n R 3) _ _ (le_trans hS hRr').
  have he : 3*(r/9)=r/3 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  by rewrite he in h.
have hThird : r/3 < r/2.
  have he : r/2 = r/3+r/6 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  by rewrite he ltrDl divr_gt0 ?ltr0n.
have hGeom s (hs : 0 < s) (hS : s <= rho) := @giusti_10_13_pole_ball_chart_half_cube R n r hr s hs
  (le_lt_trans (@hsR3 s hS) hThird).
have hOuter : 0 < outer := lt_trans hr0 hR0.
pose U := Q outer.
have hUM := (@giusti_10_7_half_cube_volume R n outer hOuter).1.
have [hPM [hPS [_ hPU]]] := @hGeom rho hRho (lexx _).
have hV : chart @` (P rho) `<=` U := subset_trans hPU
  (@giusti_10_7_half_cube_nested R n (3*rho) outer (ltW (lt_trans (@hsR rho (lexx _)) hR0))).
have hPK := @hPatch rho hRho (@hsR3 rho (lexx _)).
have [mass [hm0 hmE]] := @giusti_10_13_pole_ball_mass R n r hr rho.
pose D0 := 2*3*L0+L1.
pose Q0 := (K1+K3)*real_power (3:R) n.+1%:R.
pose Q1 := (K0+K2)*real_power (3:R) beta.
pose C0 := 2*#|J|%:R*((3^+2+B0)^+2*Q0+D0^+2*Q1).
pose C := #|J1|%:R*C0.
have hD0 := addr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 2) (ler0n R 3)) hL0) hL1.
have hQ0 : 0 <= Q0 := mulr_ge0 (addr_ge0 hK1 hK3) (real_power_nonnegative _ _).
have hQ1 : 0 <= Q1 := mulr_ge0 (addr_ge0 hK0 hK2) (real_power_nonnegative _ _).
have hC0 : 0 <= C0 := mulr_ge0 (mulr_ge0 (ler0n R 2) (ler0n R #|J|))
  (addr_ge0 (mulr_ge0 (sqr_ge0 _) hQ0) (mulr_ge0 (sqr_ge0 _) hQ1)).
exists rho,C; split; first exact hRho.
split; first exact: mulr_ge0 (ler0n R #|J1|) hC0.
move=> u g F theta a b g0 a_j b_j vmax hu hF hg hVmax hLoad hWeak hSmooth ha hb hLa hLb E0.
have [W [hMW [hLP [hW hRate]]]] := @hEndpoint u g F theta a b g0 a_j b_j vmax hu hF hg hVmax hLoad hWeak hSmooth ha hb hLa hLb.
pose Ac l q x := D x (e l) q.
pose AD i l q x := Da i l q x (e i).
pose Wp i l j x := W i l j (chart x).
pose Fp q j x := Push F (chart x) (e q) j.
pose V i l j x := \sum_q (Ac l q x*(\sum_d Wp d q j x*Ac i d x)+AD i l q x*Fp q j x).
have hDPhys i l q x (hx : P rho x) : has_norm_differential NX NS (P rho) (fun y => Ac l q y) x (Da i l q x).
  apply: (@norm_differential_restrict R X R^o NX NS strip (P rho) _ x (Da i l q x)
    (subset_trans hPS hStrip) (@PH rho x hx)).
  exact: (@hDiff i l q x (@hStrip x (@hPS x hx))).
have hPhys i l j := @giusti_10_13_actual_physical_hessian_formula R n k r hr U (P rho)
  (Hqi outer) hUM (PH rho) hPM hPS hStrip hV mass hm0 hmE F W (Da i) 3 L0
  (ler0n R 3) hL0 (fun l0 q x hx => @hAc l0 q x (@hPK x hx))
  (fun l0 q x y hx hy => @hAL l0 q x y (@hPK x hx) (@hPK y hy)) (@hDPhys i)
  hLP hW i l j.
exists V; split; first exact hPhys.
move=> s hs hS.
pose t := 3*s.
have ht : 0 < t := mulr_gt0 (ltr0n R 3) hs.
have htR := @hsR s hS.
have htO := lt_trans htR hR0.
have hs1 := le_trans hS hRho1.
have hQsub := @giusti_10_7_half_cube_nested R n t outer (ltW htO).
have [hPMs [hPSs [_ hPQ]]] := @hGeom s hs hS.
have hPKs := @hPatch s hs (@hsR3 s hS).
have hSub : P s `<=` P rho.
  by move=> x [hx hB]; split=> //; exact: lt_le_trans hx hS.
have [massS [hmS hmES]] := @giusti_10_13_pole_ball_mass R n r hr s.
have hLPs i l j : total_scalar_lp (PM s) (2:R)%:E (V i l j).
  have h := @gt_7_2_restriction_lp_bound R E (PM rho) (measure_restrict_is_measure hLeb (P rho))
    2 ltac:(by rewrite ler1n) (P s) (@measure_restrict_measurable R E Leb (P rho) (P s) hPMs)
    (V i l j) (hPhys i l j).1.
  rewrite (@measure_restrict_nested_subset R E Leb (P rho) (P s) hSub) in h.
  exact: h.1.
have [[g0r [hg0 hgB]] [[P0 [g1 [hg1 hgD]]] [[w0 [hw0 hwB]] [avg [w1 [hw1 hwD]]]]]] := @hRate t ht htR.
have hWM i : M (QM t) HT (Col W i).
  rewrite -(@measure_restrict_nested_subset R E Leb (Q outer) (Q t) hQsub).
  exact: (@measurable_function_for_restricted_measure R E HT (QM outer) (Qhm outer) (Q t) _ (hMW i)).
pose G1 i x := Col W i x-build (avg i).
have hWM1 i := @giusti_10_39_shifted_column_measurable R E n.+1 k (QM t) (Qhm t)
  (Col W i) (build (avg i)) (hWM i).
have [g0p [hg0p hg0B]] := @giusti_10_13_physical_patch_gradient_moment R n k r hr (P s) (Q t)
  hPSs hPMs hPQ (Push F) g0r hg0.1 hg0.2.
have [g1p [hg1p hg1B]] := @giusti_10_13_physical_patch_gradient_moment R n k r hr (P s) (Q t)
  hPSs hPMs hPQ (fun x => Push F x-P0) g1 hg1.1 hg1.2.
have [w0p [hw0p hw0B]] := @giusti_10_13_physical_patch_hessian_moment R n k r hr (P s) (Q t)
  hPSs hPMs hPQ (Col W) w0 hWM hw0.
have [w1p [hw1p hw1B]] := @giusti_10_13_physical_patch_hessian_moment R n k r hr (P s) (Q t)
  hPSs hPMs hPQ G1 w1 hWM1 hw1.
pose F0 i j := P0 (e i) j.
have hF0 : I (PM s) (fun x => \sum_(i < n.+1) \sum_(j < k) (Fp i j x)^+2) g0p.
  apply: (measure_integral_graph_equivalent _ hg0p)=> x y.
  by rewrite !real_total_integrand_graph elliptic_hom_norm_square /Fp.
have hF1 : I (PM s) (fun x => FSq Fp F0 x) g1p.
  apply: (measure_integral_graph_equivalent _ hg1p)=> x y.
  rewrite !real_total_integrand_graph elliptic_hom_norm_square.
  suff -> : (\sum_(i < n.+1) \sum_(j < k) ((Push F (chart x)-P0) (e i) j)^+2) = FSq Fp F0 x by [].
  apply: eq_bigr=> i _; apply: eq_bigr=> j _.
  by rewrite giusti_10_32_hom_difference_entry.
have hW0 : I (PM s) (fun x => coordSq Wp x) w0p.
  apply: (measure_integral_graph_equivalent _ hw0p)=> x y.
  by rewrite !real_total_integrand_graph (@giusti_10_30_assembled_hessian_square R E n.+1 k W (chart x)).
have hW1 : I (PM s) (fun x => Wsq Wp avg x) w1p.
  apply: (measure_integral_graph_equivalent _ hw1p)=> x y.
  rewrite !real_total_integrand_graph.
  suff -> : Full G1 (chart x) = Wsq Wp avg x by [].
  apply: eq_bigr=> i _; rewrite elliptic_hom_norm_square.
  apply: eq_bigr=> l _; apply: eq_bigr=> j _.
  by rewrite /G1 giusti_10_32_hom_difference_entry !giusti_10_61_assembled_gradientE.
have eR b0 : real_power t b0=real_power (3:R) b0*real_power s b0.
  exact: (@real_power_product R 3 s b0 (ler0n R 3) (ltW hs)).
have hQ0' : w1p+g1p <= Q0*E0*rate s.
  apply: le_trans (lerD (le_trans hw1B hwD) (le_trans hg1B hgD)) _.
  rewrite eR /Q0; have e0 : K3*E0*(real_power 3 n.+1%:R*rate s)+K1*E0*(real_power 3 n.+1%:R*rate s) =
    (K1+K3)*real_power 3 n.+1%:R*E0*rate s by ring.
  by rewrite e0.
have hQ1' : w0p+g0p <= Q1*E0*real_power s beta.
  apply: le_trans (lerD (le_trans hw0B hwB) (le_trans hg0B hgB)) _.
  rewrite eR /Q1.
  have e0 : K2*E0*(real_power 3 beta*real_power s beta)+K0*E0*(real_power 3 beta*real_power s beta) =
    (K0+K2)*real_power 3 beta*E0*real_power s beta by ring.
  by rewrite e0.
have hNN (H0 : lmodType R) (dot0 : H0 -> H0 -> R) (hH0 : is_inner_product dot0)
    (f : E -> H0) q : I nu (fun x => (inner_norm hH0 (f x))^+2) q -> 0 <= q.
  move=> hI; have hh := @total_integral_nonnegative R E nu _ _ (measure_restrict_is_measure hLeb ball)
    (fun x => sqr_ge0 _) hI.
  by rewrite lee_fin in hh.
have hE0 : 0 <= E0.
  have ha0 := @hNN Y dotY hY u a hu.2.
  have hb0 := @hNN H dotH hH F b hF.2.
  have hg00 := @hNN Y dotY hY g g0 hg.2.
  exact: addr_ge0 (mulr_ge0 (ler0n R 2) (addr_ge0 (addr_ge0 ha0 hb0) hg00)) (sqr_ge0 _).
have hSNorm x (hx : P s x) : NX (x-pole) <= s.
  have hx0 := hx.1.
  move: hx0; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
  exact: ltW.
have hAC l q x (hx : P s x) : `|Ac l q x-Ac l q pole| <= L0*s.
  exact: le_trans (@hAL l q x pole (@hPKs x hx) hpK) (@ler_wpM2l R _ hL0 _ _ (@hSNorm x hx)).
have hADC i l q x (hx : P s x) : `|AD i l q x-AD i l q pole| <= L1*s.
  exact: le_trans (@hDL i l q x pole (@hPKs x hx) hpK) (@ler_wpM2l R _ hL1 _ _ (@hSNorm x hx)).
pose L i l j := \sum_q (Ac l q pole*(\sum_d avg d q j*Ac i d pole)+AD i l q pole*F0 q j).
have hFull (q : J1) : exists b, I (PM s) (fun x => (V q.1.1 q.1.2 q.2 x-L q.1.1 q.1.2 q.2)^+2) b /\
    b <= C0*E0*rate s.
  case: q=> [[i l] j].
  have h := @giusti_10_13_physical_hessian_mixing_moment R E n.+1 k Ac AD Wp Fp avg F0 pole Leb hLeb (P s)
    i l j 3 B0 (L0*s) (L1*s) w1p g1p w0p g0p massS (ler0n R 3) hB0
    (mulr_ge0 hL0 (ltW hs)) (mulr_ge0 hL1 (ltW hs)) hmS hmES
    (fun l0 q => @hAc l0 q pole hpK) (fun l0 q x hx => @hAc l0 q x (@hPKs x hx))
    hAC (@hDP i l) (@hADC i l) (hLPs i l j) hW1 hF1 hW0 hF0.
  have [d [hd /andP[_ hD]]] := h.
  exists d; split; first exact hd.
  apply: le_trans hD _.
  pose S := (3^+2+B0)^+2.
  have e0 : 2*3*(L0*s)+L1*s=D0*s by rewrite /D0; ring.
  rewrite e0.
  have hR : (D0*s)^+2*(w0p+g0p) <= D0^+2*(Q1*E0)*rate s.
    apply: le_trans (@ler_wpM2l R _ (sqr_ge0 _) _ _ hQ1') _.
    have e1 : (D0*s)^+2*(Q1*E0*real_power s beta) =
        D0^+2*(Q1*E0)*real_power s (beta+2).
      rewrite exprMn real_power_add_exponents_positive // (@real_power_natural_exponent R s 2 (ltW hs)).
      ring.
    rewrite e1.
    apply: (@ler_wpM2l R _ (mulr_ge0 (sqr_ge0 _) (mulr_ge0 hQ1 hE0))).
    exact: (@real_power_exponent_order_below_one R s n.+1%:R (beta+2) (ltW hs) hs1
      ltac:(by rewrite ltr0n) hExp).
  have e1 : C0*E0*rate s = 2*#|J|%:R*(S*(Q0*E0*rate s)+D0^+2*(Q1*E0)*rate s) by rewrite /C0 /S; ring.
  rewrite e1.
  apply: (@ler_wpM2l R _ (mulr_ge0 (ler0n R 2) (ler0n R #|J|))).
  exact: lerD (@ler_wpM2l R S (sqr_ge0 _) _ _ hQ0') hR.
have [d hd] := choice hFull.
exists L,(\sum_q d q); split.
- have h := @elliptic_finite_test_integrals_sum R E (PM s) (measure_restrict_is_measure hLeb (P s)) J1 _ d
    (fun q => (hd q).1).
  apply: (measure_integral_graph_equivalent _ h)=> x q.
  rewrite !real_total_integrand_graph.
  rewrite (pair_bigA _ (fun i l => \sum_(j < k) (V i l j x-L i l j)^+2)).
  by rewrite (pair_bigA _ (fun il j => (V il.1 il.2 j x-L il.1 il.2 j)^+2)).
have h : (\sum_q d q) <= \sum_(q : J1) C0*E0*rate s.
  by apply: ler_sum=> q _; exact: (hd q).2.
have eCount : #|[pred _ : J1 | true]| = #|J1| by apply: eq_card=> x.
rewrite sumr_const eCount -[(_ *+ _)]mulr_natr in h.
have he : #|J1|%:R*C0*E0*rate s = (C0*E0*rate s)*#|J1|%:R by ring.
by rewrite /C he.
Qed.
End BoundaryPoleHessianEndpoint.
