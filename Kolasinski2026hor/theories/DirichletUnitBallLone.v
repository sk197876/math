(** MK2, Lemma 6.11, p. 19. Solve the adjoint Dirichlet
    equation on the unit ball, estimate its bounded-load pairing,
    and take the Lebesgue dual supremum. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanDistributionMeasureContext InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP Distributions FiniteCoordinates FieldCoordinateFunctional
  CurrentMapDifferential EllipticSystemForms EllipticSymbolOperator SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP PartialFunctionBasic
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP SummableRealArithmetic RestrictedIntegralIdentity
  ScalarCountableEmbedding
  BorelFunctionUP RealSubsetIntegralAgreement MeasureIntegralGraphEquivalence
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm TotalScalarArithmetic TotalScalarMeasurability
  FunctionLatticeSeminormUP ExtendedRealOrderLimit VectorDaniellPairingMeasurability RealMetricBackground
  RealPower CoveringFamilyUP MetricClosedBalls.
From GT2001 Require Import PotentialMorreyMollification SobolevGradientLength.
From Giusti2003 Require Import BoundaryScalarProjectionMoment BoundaryCoefficientMeasurability.
From MK2 Require Import VectorSobolevTrace NegativeNorms EllipticOperators Ellipticity CoefficientPath.
From MK2 Require Import DirichletSobolevSpace DirichletSobolevJets DirichletLoadSpace DirichletActualContinuation
  DirichletAdjointRegularity DirichletAdjointTests DirichletAdjointPairing DirichletCoefficientRepresentative
  DirichletLoneTests AdjointBoundedDuality AdjointPolarTests.
From Federer Require Import AdmissibleDeformationRectifiableRestriction
  InnerNormInequalities CoordinateProjection SphereIntegralParametric.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletUnitBallLone.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Local Notation B := [set x : E | `|x|<1].
Local Notation U := [set x : E | NX (x-(0:E))<1].
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure hLeb B).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation L p f := (total_scalar_lp mu p%:E f).
Local Notation N p f := (finite_total_scalar_lp_norm mu p%:E f).
Local Notation length u := (fun x : E => NY (u x)).
Local Notation D phi := (@current_map_differential R m k B phi).
Local Notation DD hB := (@distribution_space R X Y NX NY GX GY B hB).
Local Notation Neg hB := (@mk2_6_6_negative_norm R m k B hB 0 +oo).
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation G := (@mk2_6_11_sobolev_gradient R m k).
Local Notation Path a t := (@mk2_6_11_path_coefficient R m k a t).
Local Notation Lim seq a := (extended_order_limit (fun i => (seq i)%:E) a%:E).

Theorem mk2_6_11_unit_ball_lone_estimate :
  exists (eps : R) (Gamma : R -> R), 0 < eps <= 1/2 /\
  (forall s t, s <= t -> Gamma s <= Gamma t) /\
  forall Lam, 0 <= Lam -> 0 < Gamma Lam /\
  forall (hB : forall x, B x -> norm_domain_interior NX B x) (a : X -> A) u F (S : DD hB),
    @mk2_6_16_vector_w1p_zero_trace R m k B hB 1 u F ->
    @mk2_6_2_T_action R m k B hB setT a F S ->
    measure_almost_everywhere mu [set x | (op (a x-b0)%R <= eps%:E)%E] ->
    (forall x y, B x -> B y -> (op (a x-a y)%R <= (Lam*NX (x-y))%:E)%E) ->
    ((N 1 (length u))%:E <= (Gamma Lam)%:E * Neg hB S)%E.
Proof.
pose p := (2 * m%:R : R).
have hm0 : (0 < m)%N by rewrite ltn0Sn.
have hm1 : 1 <= (m%:R : R) by rewrite ler1n.
have hmR : 0 < (m%:R : R) := lt_le_trans ltr01 hm1.
have hp : 2 <= p.
  have h := @ler_wpM2l R 2 (ler0n R 2) _ _ hm1.
  by rewrite mulr1 in h.
have hpM : m%:R < p by rewrite /p -[m%:R in ltLHS]mul1r ltr_pM2r ?ltr1n.
have hp1 : 1 < p := lt_le_trans (ltr1n R 2) hp.
have [eps [C1 [C2 [C3 [h0 [heps [hC1 [hC2 [hC3 hSolve]]]]]]]]] :=
  @mk2_6_11_unit_ball_signed_dirichlet_path R n k p hp hpM.
have eUB : U=B by apply/seteqP; split=> x; rewrite /= subr0 inner_norm_topologyE.
have hBall : B=metric_open_ball (0:E) 1.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0 inner_norm_topologyE.
have hBOpen : open B by rewrite hBall; exact: metric_open_ball_open.
have hBMeas : measure_measurable Leb B.
  by rewrite -eUB; exact: (@gt_ball_lebesgue_measurable R m (0:E) 1).
have hBN : @open (real_norm_metric_space GX) B.
  exact: (continuousP _).1 (@euclidean_distribution_norm_to_inner R m) B hBOpen.
have [hMass hOm] := @euclidean_unit_ball_volumeE R m.
have hVol : mu setT=omega%:E.
  rewrite /measure_restrict setIT; exact: hMass.
have hNormal (B0 : set E) (hB0 : forall x, B0 x -> norm_domain_interior NX B0 x) :
    U = B0 -> exists C, 0 <= C /\ forall (v : V) K,
    @mk2_6_11_sobolev_coordinates R m k B0 hB0 p v ->
    0 <= K -> \sum_(j : J) finite_total_scalar_lp_norm (measure_restrict Leb B0) p%:E (v j) <= K ->
    let M := C*K in let mu0 := measure_restrict Leb B0 in
    is_measure_measurable_function mu0 (partial_function_total (G v : E -> HT)) /\
    measure_almost_everywhere mu0 [set x | NH (G v x) <= M] /\
    exists (phi : nat -> X -> Y) (B0test : nat -> R),
      (forall i, is_elliptic_system_test B0 (phi i)) /\
      (forall i, 0 <= B0test i <= M+1) /\ Lim B0test M /\
      (forall i x, B0 x -> NH (@current_map_differential R m k B0 (phi i) x) <= B0test i) /\
      measure_almost_everywhere mu0 [set x |
        Lim (fun i => NH (@current_map_differential R m k B0 (phi i) x-G v x)) 0].
  move=> e; move: hB0; rewrite -e => hB0.
  have -> : hB0 = @gt_ball_norm_domain_interior R m (0:E) 1 := Prop_irrelevance _ _.
  exact: (@mk2_6_11_adjoint_regularized_tests R m k p hm0 hp hpM).
have [C [hC hReg]] := @hNormal B h0 eUB.
pose C4of (Lam : R) := 2*C1*(1+C2*C3*Lam).
pose K5of Lam := real_power omega p^-1*(C*C4of Lam).
pose Gamma Lam := 1+K5of Lam.
exists eps, Gamma; split=> //; split.
- move=> s t hst; rewrite /Gamma /K5of /C4of lerD2l.
  apply: (@ler_wpM2l R _ (real_power_nonnegative omega p^-1)).
  apply: (@ler_wpM2l R C hC).
  apply: (@ler_wpM2l R _ (mulr_ge0 (ler0n R 2) hC1)).
  rewrite lerD2l; exact: (@ler_wpM2l R _ (mulr_ge0 hC2 hC3) _ _ hst).
move=> Lam hLam.
pose C4 := C4of Lam.
pose K5 := K5of Lam.
have hC4 : 0 <= C4 by rewrite /C4 /C4of mulr_ge0 ?addr_ge0 ?ler0n ?ler01 ?mulr_ge0.
have h5 : 0 <= K5 := mulr_ge0 (real_power_nonnegative _ _) (mulr_ge0 hC hC4).
have hGamma : 0 < 1+K5 := ltr_wpDr h5 ltr01.
split; first exact: hGamma.
move=> hB a u F S hu hAct hNear hLip.
change ((N 1 (length u))%:E <= (1+K5)%:E * Neg hB S)%E.
have he0 := ltW (andP heps).1.
have hHalf : (1 / 2 : R) < 1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have he1 : eps < 1 := le_lt_trans (andP heps).2 hHalf.
have hPt := @mk2_6_11_pointwise_coefficient_smallness R m k B hBOpen a Lam eps hLam hLip hNear.
have hK : 0 <= 1+eps := addr_ge0 ler01 he0.
have hOp x (hx : B x) := (@mk2_6_9_form_perturbation R m k (a x) eps he0 he1 (hPt x hx)).2.
have [a0 [hOn hBorel]] := @mk2_6_11_borel_coefficient_path R m k B a Lam (1+eps) hBN hLam hK hOp hLip.
have eOne x : Path a0 1 x=a0 x by rewrite /mk2_6_11_path_coefficient scale1r addrCA subrr addr0.
have hBorel0 v w : is_borel_function (fun x : E => (elliptic_form_value (a0 x) v w : RT)).
  have e : (fun x : E => (elliptic_form_value (a0 x) v w : RT)) =
      (fun x : E => (elliptic_form_value (Path a0 1 x) v w : RT)).
    by apply: funext=> x; rewrite eOne.
  rewrite e; exact: hBorel.
have hPt0 x : B x -> (op (a0 x-b0)%R <= eps%:E)%E.
  move=> hx; rewrite (hOn x hx); exact: (hPt x hx).
have hLip0 x y : B x -> B y -> (op (a0 x-a0 y)%R <= (Lam*NX (x-y))%:E)%E.
  move=> hx hy; rewrite (hOn x hx) (hOn y hy); exact: (@hLip x y hx hy).
have hAct0 : @mk2_6_2_T_action R m k B hB setT a0 F S.
  apply: (@mk2_6_3_T_common_domain R m k B hB setT setT a a0 F F S erefl _ hAct)=> x [_ hx].
  by rewrite (hOn x hx).
have hAE : measure_almost_everywhere mu [set x | (op (a0 x) <= (1+eps)%:E)%E].
  apply: (@measure_almost_everywhere_mono R E mu hm B _ _ (@measure_restrict_almost_everywhere_set R E Leb hLeb B)).
  move=> x hx; change (op (a0 x) <= (1+eps)%:E)%E.
  rewrite (hOn x hx); exact: (hOp x hx).
have hB1 : L 1 (length u) := hu.1.2.2.1.
have hB0 := @mk2_6_11_nonnegative_lone_integral R m B _ hB1 (fun x => inner_norm_nonnegative hY _).
have hCoord j : L 1 (fun x => u x j).
  pose P := @field_coordinate_functional R k j.
  have hN y : `|P y| <= NY y.
    have h := @inner_cauchy R Y dot hY y (@coordinate_basis R k j).
    by rewrite euclidean_inner_basis coordinate_basis_inner_norm mulr1 in h.
  have hMeas := @giusti_10_3_scalar_projection_measurable R E Y dot hY mu hm P (hom_linear P) hN u hu.1.1.
  apply: (@total_scalar_lp_domination R E mu hm 1%:E (length u) _ hB1 hMeas)=> x.
  by rewrite (ger0_norm (inner_norm_nonnegative hY _)); exact: hN.
have hNeg0 := @mk2_6_6_negative_norm_nonnegative R m k B hB 0 +oo S (leey _).
case: (eqVneq (Neg hB S) (+oo)%E)=> hNegInf.
- have hGammaE : (0 < (1+K5)%:E)%E by rewrite lte_fin.
  by rewrite hNegInf (gt0_muley hGammaE) leey.
have hNegFin : Neg hB S \is a fin_num.
  rewrite fin_numElt; apply/andP; split.
  - exact: lt_le_trans (ltNyr (0:R)) hNeg0.
  by rewrite lt_neqAle hNegInf leey.
pose C0 := fine (Neg hB S).
have eNeg : Neg hB S = C0%:E := esym (fineK hNegFin).
have hC0 : 0 <= C0 by move: hNeg0; rewrite eNeg lee_fin.
pose c := C0*(C*C4).
have hAdj f : L p f -> (forall x, 0 <= f x) -> (exists b, forall x, f x <= b) -> N p f <= 1 ->
    exists q, I (fun x => NY (u x)*f x) q /\ q <= c.
  move=> hf hf0 [b hb] hfN.
  have hb0 : 0 <= b := le_trans (hf0 0) (hb 0).
  have [theta [hTheta [hTN [hThetaB hPolar]]]] := @mk2_6_11_bounded_polar_test R E k mu hm p u f (ltW hp1) hCoord hf hf0.
  pose K := C4*N p (length theta).
  have hLp := @gt_sobolev_gradient_length_lp R E k mu hm p (ltW hp1) theta hTheta.
  have hLp0 := @function_seminorm_nonnegative R E (total_scalar_lp mu p%:E) (finite_total_scalar_lp_norm mu p%:E)
    (@finite_total_scalar_lp_norm_laws R E mu hm p%:E) _ hLp.
  have hK0 : 0 <= K := mulr_ge0 hC4 hLp0.
  have [v [hv [hVK hEq]]] := @hSolve a0 Lam hLam hPt0 hLip0 hBorel 1 theta ltac:(by rewrite ler01 lexx) hTheta.
  have [hG [hGB [phi [Btest [hPhi [hBtest [hBL [hGrad hGL]]]]]]]] := @hReg v K hv hK0 hVK.
  have hFb : measure_almost_everywhere mu [set x | NY (theta x) <= b].
    apply: (@measure_almost_everywhere_mono R E mu hm setT _ _ (measure_almost_everywhere_true hm))=> x _.
    exact: le_trans (hThetaB x) (hb x).
  have hWeak zeta : is_elliptic_system_test B zeta -> exists q,
    I (fun x => dot (theta x) (zeta x)) q /\ is_elliptic_energy B a0 (G v) (D zeta) (-q).
    move=> hz; have [q [hq hQ]] := hEq zeta hz.
    exists q; split.
    - apply: (@restricted_integral_zero_extension_iff R E Leb hLeb B _ _ hBMeas).2.
      apply: (real_subset_integral_agreement _ hQ)=> x hx.
      exact: inner_symmetric hY _ _.
    rewrite /is_elliptic_energy in hq *.
    apply: (real_subset_integral_agreement _ hq)=> x hx.
    by rewrite eOne /elliptic_form_value sform2_symmetric.
  have hMeas := @giusti_10_3_chart_total_pairing_measurable R m k a0 hBorel0 B (G v) F hG hu.1.2.1.
  have hConv := @mk2_6_11_adjoint_paired_gradient_limit R m k phi (G v) F a0 (1+eps) hK.
  rewrite eUB in hConv.
  have hPairConv := hConv hAE hGL.
  pose g x := NY (u x)*f x.
  have hgMeas := @scalar_real_integrand_measurable R E mu hm g
    (@measurable_total_scalar_product R E mu hm _ _ hB1.2.1 hf.2.1).
  have hCap := @real_total_integral_scale R E mu hm (length u) (N 1 (length u)) b hB0.
  have hDom x : `|g x| <= b*NY (u x).
    rewrite /g (ger0_norm (mulr_ge0 (inner_norm_nonnegative hY _) (hf0 x))) [NY (u x)*f x]mulrC.
    exact: (@ler_wpM2r R (NY (u x)) (inner_norm_nonnegative hY _) _ _ (hb x)).
  have [q [hq _]] := @real_total_dominated_integral R E mu hm g (fun x => b*NY (u x)) _ hgMeas hCap hDom.
  have hI0 : I (fun x => dot (theta x) (u x)) q.
    apply: (measure_integral_graph_equivalent _ hq)=> x z.
    by rewrite !real_total_integrand_graph /g hPolar mulrC.
  have hPair := @mk2_6_11_lone_adjoint_pairing R m k B hB hBMeas a0 (1+eps) u theta F (G v) S b C0 (C*K) q phi Btest
    hu hAct0 ltac:(by rewrite eNeg) hK (mulr_ge0 hC hK0) hb0 hAE hFb hGB hI0 hWeak hPhi hBtest hBL hGrad hMeas hPairConv.
  exists q; split=> //.
  apply: le_trans (le_trans (ler_norm q) hPair) _.
  have hTK : N p (length theta) <= 1 := le_trans hTN hfN.
  have hA := @ler_wpM2l R c (mulr_ge0 hC0 (mulr_ge0 hC hC4)) _ _ hTK.
  rewrite mulr1 in hA.
  by move: hA; rewrite /c /K -!mulrA.
have [_ [_ hFinal]] := @mk2_6_11_lone_bound_from_bounded_adjoint_tests R E mu hm p omega c hp1 (ltW hOm) hVol
  (length u) (N 1 (length u)) hB1 (fun x => inner_norm_nonnegative hY _) hB0 hAdj.
rewrite eNeg -EFinM lee_fin.
apply: le_trans hFinal _.
have e : real_power omega p^-1*c = K5*C0 by rewrite /K5 /K5of /c /C4; ring.
rewrite e; apply: (@ler_wpM2r R C0 hC0).
by rewrite lerDr ler01.
Qed.
End DirichletUnitBallLone.
