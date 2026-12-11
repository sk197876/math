(** Giusti (2003), section 10.3, Theorem 10.13, p. 366.
    The flat-boundary local estimate in (10.54), with the
    volume load supplied with its uncentred Morrey and
    centred Campanato bounds. This includes bounded volume
    data at the exponent used for (10.63). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness
  RealNormUP Hom SymmetricForms SymmetricOperatorNorm EuclideanLebesgueDimensions
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasureAlmostUP
  AdmissibleDeformationRectifiableRestriction FiniteBorelProductRestriction
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP RadialHolderExtensionPolar BorelFunctionUP RealMetricBackground
  EllipticSystemForms EllipticFiniteTestIntegrals RealPower RealPowerDivision RealPowerNaturalHausdorff.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryHalfCube BoundarySquareRestriction BoundaryWeakDerivativeRestriction.
From Giusti2003 Require Import BoundaryMatchingTraceSubtraction BoundaryHessianCoefficientContraction
  BoundaryVariableHessianEstimates BoundaryHessianMorrey
  BoundaryHessianCampanatoIteration BoundaryHessianCentredProfile.
From Federer Require Import MeasureIntegralGraphEquivalence.
From Giusti2003 Require Import DirichletGradientAssembly.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianCampanato.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation form := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation qi s := (@giusti_10_7_half_cube_interior R n s).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu s := (measure_restrict Leb (Q s)).
Local Notation hm s := (measure_restrict_is_measure hLeb (Q s)).
Local Notation I s f b := (is_measure_integral (mu s) (real_total_integrand f) b%:E).
Local Notation MF s T f := (is_measure_measurable_function (mu s) (partial_function_total (f : E -> T))).
Local Notation MY s f b := (MF s YT f /\ I s (fun x => (NY (f x))^+2) b).
Local Notation MH s f b := (MF s HT f /\ I s (fun x => (NH (f x))^+2) b).
Local Notation sq G := (fun x => \sum_(i < m) (NH (G i x))^+2).
Local Notation e := (@coordinate_basis R m).
Local Notation col F l j := (fun x => F x (e l) j).
Local Notation D2 s F G := (forall i l j, has_weak_derivative (qi s)
  (gt_one_coordinate_multiindex i) (col F l j) (col (G i) l j)).
Local Notation Htrace := (@giusti_10_32_flat_trace R n k).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation op := (symmetric_operator_norm GH.1 (fun s : R^o => Num.norm s)).
Local Notation contract := (@giusti_10_44_hessian_contraction R m k).
Variables (A : X -> form) (A0 : form) (omega : R -> R).
Variables (outer alpha lambda L c M eta : R).
Hypotheses (hOuter : 0 < outer) (hAlpha : 0 < alpha) (hAlpha1 : alpha <= 1)
  (hLambda : 0 < lambda) (hLamDim : lambda < m%:R+2*alpha)
  (hL : 0 <= L).
Hypotheses (hA : forall p q, is_borel_function
  (fun x : E => (elliptic_form_value (A x) p q : real_line_metric R)))
  (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A0 (rank v w) (rank v w))
  (hM : 0 < M) (hA0 : (op A0 <= M%:E)%E)
  (hEta : 0 < eta) (hEta1 : eta < 1).
Hypotheses (hOmega : forall s, 0 < s -> s < outer -> 0 <= omega s <= L*real_power s alpha)
  (hFreeze : forall s, 0 < s -> s < outer -> forall x, Q s x ->
    (op (A0-A x)%R <= (omega s)%:E)%E)
  (hMod : forall eps, 0 < eps -> exists r, 0 < r /\
    forall s, 0 < s -> s < r -> omega s^+2 <= eps).
Local Notation mass s := (s*(2*s)^+n).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation mean s G avg := (forall i l j, I s (col (G i) l j) (avg i l j*mass s)).
Local Notation centered G avg := (fun i x => G i x-build (avg i)).

Theorem giusti_10_13_half_cube_hessian_campanato :
  exists beta r0 K : R, 0 < beta /\ beta < m%:R /\ lambda < beta+2*alpha /\
    0 < r0 /\ r0 < outer /\ 0 <= K /\
    forall (u g : X -> Y) (F : X -> H) (G : 'I_m -> X -> H)
      (b0 : 'I_m -> R) B S,
      Htrace u F -> D2 outer F G ->
      measure_almost_everywhere (mu outer)
        [set x : E | g x = -contract (A x) (fun i => G i x)] ->
      (forall i, MH outer (G i) (b0 i)) -> 0 <= B -> 0 <= S ->
      (forall s, 0 < s -> s < outer -> exists q, MY s g q /\ q <= B*real_power s beta) ->
      (forall s, 0 < s -> s < outer -> exists (gavg : Y) q,
        MY s (fun x => g x-gavg) q /\ q <= S*real_power s lambda) ->
      forall t, 0 < t -> t < r0 ->
        exists avg b, mean t G avg /\ I t (sq (centered G avg)) b /\
          0 <= b <= K*((\sum_i b0 i)+B+S)*real_power t lambda.
Proof.
have hm0 : 0 < (m%:R:R) by rewrite ltr0n.
have [beta [hBeta [hBetaM hBetaLam]]] := @giusti_10_13_morrey_exponent R m%:R alpha lambda hm0 hLamDim.
have hOm0 s (hs : 0 < s) (hso : s < outer) : 0 <= omega s := (andP (@hOmega s hs hso)).1.
have [rM [KM [hRM [hRMOut [hKM hMorrey]]]]] :=
  @giusti_10_11_half_cube_hessian_morrey R n k A A0 omega outer beta c M eta
    hBeta hBetaM hOuter hA hc hRank hM hA0 hEta hEta1 hOm0 hFreeze hMod.
have [C [hC hOsc]] := @giusti_10_45_half_cube_variable_hessian_oscillation R n k
  A A0 c hA hc hRank M hM hA0 eta hEta hEta1.
pose r1 := Order.min rM 1.
have hr1 : 0 < r1 by rewrite /r1 lt_min hRM ltr01.
have hr1M : r1 <= rM by rewrite /r1 ge_min lexx.
have hr1Out := le_lt_trans hr1M hRMOut.
have hr1L : r1 <= 1 by rewrite /r1 ge_min lexx orbT.
have hD : lambda < (m.+2%:R:R).
  have e : (m.+2%:R:R) = m%:R+2 by rewrite -[m.+2%:R]natr1 -[m.+1%:R]natr1; ring.
  rewrite e; apply: lt_le_trans hLamDim _.
  have h2 := @ler_wpM2l R 2 (ler0n R 2) _ _ hAlpha1.
  by rewrite mulr1 in h2; exact: lerD (lexx _) h2.
have [r2 [K2 [hr2 [hr21 hIter]]]] :=
  @giusti_10_13_campanato_from_frozen_oscillation R C L alpha beta lambda m.+2%:R r1
    hC hL hLambda hD (ltW hBetaLam) hr1 hr1L.
pose r0 := r2/2.
have hr0 : 0 < r0 by rewrite /r0 divr_gt0 // ltr0n.
have hr02 : r0 < r2 by rewrite /r0; lra.
have hr0Out := lt_trans (lt_le_trans hr02 hr21) hr1Out.
pose w := (real_power r0 lambda)^-1.
pose W := L^+2*KM+1.
pose K := Num.norm K2*(w+C*W).
have hw : 0 <= w by rewrite /w invr_ge0; exact: real_power_nonnegative.
have hW0 : 0 <= W := addr_ge0 (mulr_ge0 (sqr_ge0 L) hKM) ler01.
have hK := mulr_ge0 (normr_ge0 K2) (addr_ge0 hw (mulr_ge0 hC hW0)).
exists beta,r0,K; split; first exact hBeta.
split; first exact hBetaM.
split; first exact hBetaLam.
split; first exact hr0.
split; first exact hr0Out.
split; first exact hK.
move=> u g F G b0 B S hTrace hW hEq hG hB hS hData hMeanData.
have [phi [avg [a0 [hPos [hMono hProfile]]]]] :=
  @giusti_10_13_half_cube_hessian_centred_profile R n k outer G b0 hOuter hG.
have hUncentered s (hs : 0 < s) : s < r1 ->
  exists b : 'I_m -> R,
    (forall i, MH s (G i) (b i)) /\ \sum_i b i <= KM*((\sum_i b0 i)+B)*real_power s beta.
  move=> hs1.
  have hso := lt_trans hs1 hr1Out.
  have hSub := @giusti_10_7_half_cube_nested R n s outer (ltW hso).
  have hMeas := (@giusti_10_7_half_cube_volume R n s hs).1.
  have hEach i : exists c0, MH s (G i) c0.
    have [hF [d [hd _]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb
      (Q outer) (Q s) hSub hMeas (G i) (b0 i) (hG i).1 (hG i).2.
    by exists d.
  have [b hb] := choice hEach.
  have hT := @elliptic_finite_test_integrals_sum R E (mu s) (hm s) 'I_m _ _
    (fun i => (hb i).2).
  have [d [hd /andP[_ hD0]]] := @hMorrey u g F G b0 B hTrace hW hEq hG hB hData
    s hs (lt_le_trans hs1 hr1M).
  have eD := EFin_inj (measure_integral_unique hT hd).
  by exists b; split=> //; rewrite eD.
have hB0 i : 0 <= b0 i.
  have hi := @total_integral_nonnegative R E (mu outer) _ _ (hm outer)
    (fun x => sqr_ge0 (NH (G i x))) (hG i).2.
  by rewrite lee_fin in hi.
have hSum0 : 0 <= \sum_i b0 i by apply: sumr_ge0=> i _; exact: hB0.
pose J := KM*((\sum_i b0 i)+B).
have hJ : 0 <= J := mulr_ge0 hKM (addr_ge0 hSum0 hB).
pose energy s := J*real_power s beta.
have hEnergy s : 0 < s -> s < r1 -> 0 <= energy s <= J*real_power s beta.
  by move=> _ _; rewrite /energy lexx andbT; exact: mulr_ge0 hJ (real_power_nonnegative _ _).
have hOm s (hs : 0 < s) (hs1 : s < r1) := @hOmega s hs (lt_trans hs1 hr1Out).
have hStep s t : 0 < t -> t <= s -> s < r1 ->
  phi t <= C*(real_power (t/s) m.+2%:R*phi s+omega s^+2*energy s+S*real_power s lambda).
  move=> ht hts hs1.
  have hs := lt_le_trans ht hts.
  have hso := lt_trans hs1 hr1Out.
  have hto := le_lt_trans hts hso.
  have hSub := @giusti_10_7_half_cube_nested R n s outer (ltW hso).
  have hE := @measure_restrict_almost_everywhere R E (mu outer) (hm outer) (Q s) _ hEq.
  rewrite (@measure_restrict_nested_subset R E Leb (Q outer) (Q s) hSub) in hE.
  have hWeakAt i l j := @giusti_10_3_weak_derivative_restrict R m (Q s) (Q outer)
    (qi s) (qi outer) hSub 1%N (gt_one_coordinate_multiindex i) _ _ (hW i l j).
  have [b [hb hB1]] := @hUncentered s hs hs1.
  have [gavg [q [hq hQ]]] := hMeanData s hs hso.
  have [hMean [hCen [hMom [ePhi _]]]] := hProfile s hs (ltW hso).
  have [avg0 [d0 [hAvg [hD0 hCap]]]] := @hOsc s t (omega s) hs ht hts
    (hOm0 s hs hso) (@hFreeze s hs hso) u g F G gavg q b hTrace hq hE hWeakAt hb
    (fun i => build (avg s i)) (a0 s) hCen.
  have [hAvg0 [_ [hAt _]]] := hProfile t ht (ltW hto).
  have hMass : 0 < mass t := mulr_gt0 ht (exprn_gt0 n (mulr_gt0 (ltr0n R 2) ht)).
  have hmass0 : mass t != 0 by rewrite gt_eqF.
  have eAvg : avg0 = avg t.
    apply: funext=> i; apply: funext=> l; apply: funext=> j.
    apply: (@mulIf R (mass t) hmass0).
    exact: EFin_inj (measure_integral_unique (hAvg i l j) (hAvg0 i l j)).
  rewrite eAvg in hD0.
  have eD := EFin_inj (measure_integral_unique hAt hD0).
  rewrite eD ePhi.
  apply: le_trans hCap _.
  have hDiv : 0 <= t/s := divr_ge0 (ltW ht) (ltW hs).
  rewrite (@real_power_natural_exponent R (t/s) m.+2 hDiv).
  apply: (@ler_wpM2l R C hC).
  apply: lerD; last exact hQ.
  rewrite lerD2l /energy /J.
  exact: (@ler_wpM2l R ((omega s)^+2) (sqr_ge0 _) _ _ hB1).
move=> t ht ht0.
have [htMean [_ [htI _]]] := hProfile t ht (ltW (lt_trans ht0 hr0Out)).
exists (avg t),(phi t); split; first exact htMean.
split; first exact htI.
apply/andP; split; first exact: hPos.
have h := @hIter phi energy omega J S hJ hS hPos hMono hEnergy hOm hStep r0 t ht ht0 hr02.
rewrite (@real_power_division R t r0 lambda (ltW ht) hr0) in h.
have [_ [_ [_ [_ hPhi0]]]] := hProfile r0 hr0 (ltW hr0Out).
pose d := real_power t lambda.
have hd : 0 <= d := real_power_nonnegative t lambda.
have e0 : K2*(d*w*phi r0+C*(L^+2*J+S)*d) = K2*(w*phi r0+C*(L^+2*J+S))*d by ring.
rewrite -/d -/w e0 in h.
apply: le_trans h _.
apply: (@ler_wpM2r R d hd).
have ha0 : 0 <= w*phi r0+C*(L^+2*J+S).
  exact: addr_ge0 (mulr_ge0 hw (hPos r0 hr0))
    (mulr_ge0 hC (addr_ge0 (mulr_ge0 (sqr_ge0 L) hJ) hS)).
apply: le_trans (@ler_wpM2r R _ ha0 _ _ (ler_norm K2)) _.
have hBudget : w*phi r0+C*(L^+2*J+S) <= (w+C*W)*((\sum_i b0 i)+B+S).
  apply: le_trans (lerD (@ler_wpM2l R w hw _ _ hPhi0) (lexx _)) _.
  rewrite -subr_ge0.
  have eB : (w+C*W)*((\sum_i b0 i)+B+S)-(w*(\sum_i b0 i)+C*(L^+2*J+S)) =
      w*(B+S)+C*((\sum_i b0 i)+B+L^+2*KM*S) by rewrite /W /J; ring.
  rewrite eB.
  exact: addr_ge0 (mulr_ge0 hw (addr_ge0 hB hS)) (mulr_ge0 hC
    (addr_ge0 (addr_ge0 hSum0 hB) (mulr_ge0 (mulr_ge0 (sqr_ge0 L) hKM) hS))).
have hFinal := @ler_wpM2l R (Num.norm K2) (normr_ge0 K2) _ _ hBudget.
have eFinal : K*((\sum_i b0 i)+B+S) = Num.norm K2*((w+C*W)*((\sum_i b0 i)+B+S)).
  by rewrite /K; ring.
by rewrite eFinal.
Qed.
End BoundaryHessianCampanato.
