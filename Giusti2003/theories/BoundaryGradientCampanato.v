(** Giusti (2003), section 10.3, Theorem 10.12, p. 366.
    Use the gradient Morrey bound in (10.51) for the frozen
    coefficient error in (10.43), then apply the same Campanato
    iteration as in (10.54) to the gradient's centred moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanRankOneOperatorPairing FiniteCoordinates EuclideanCoordinateTopology Hom
  HomCompositionDeterminant FiniteNormMetricPolish InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealMetricBackground SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticIntegrationByParts EllipticL2 EllipticL2Domination EllipticL2SquaredIntegral EllipticSymbolOperator Bilinear
  TotalScalarMeasurability RealTotalMeasurabilityProjection MeasurableGraphEquivalence PartialNormPower RealPowerNaturalHausdorff RealPower
  ExtendedPositivePower
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableTotalBasic RealNormUP NormMetric
  PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic TotalScalarCutoff
  NormOpenDomainLaws NormDifferentialUP NormRegularity CurrentMapDifferential EllipticTestExtension
  VectorDaniellPairingMeasurability RadialHolderExtensionPolar BorelFunctionUP BorelFunctionBasic NormMetricScaleContinuity
  MeasureIntegralAlmostEquality LatticeL1ApproximationLaws.
From Giusti2003 Require Import BoundaryCoefficientMeasurability DirichletFieldMeasurability BoundaryEnergyPassage.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundarySupportedCoefficientPair BoundarySmoothTestMoments BoundaryChartZeroTraceTest.
From Giusti2003 Require Import BoundaryGradientLoadGeneralComparison BoundaryDivergenceCoefficientFlux BoundaryDirichletZeroExtension
  BoundaryInhomogeneousGradientEstimates BoundaryTraceDifferenceMoment
  BoundaryFreezeDivergenceEquation BoundaryMatchingTraceSubtraction BoundaryNormalAffineTests.
From Giusti2003 Require Import DirichletGradientAssembly BoundaryMeasurableScalarProduct.
From Federer Require Import MeasureIntegralUniqueness RealPowerDivision RealPowerNaturalHausdorff.
From Giusti2003 Require Import BoundaryVariableGradientEstimates BoundaryCampanatoFrozenIteration BoundarySquareRestriction.
From Giusti2003 Require Import BoundaryCampanatoMeanMonotonicity BoundaryHessianCampanatoIteration BoundaryGradientMeanComparison.
From Giusti2003 Require Import BoundaryGradientMorrey.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryGradientCampanato.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation Form := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation G := (inner_norm_real_norm hH).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation E := (inner_metric_space hX).
Local Notation T := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation e := (@coordinate_basis R m).
Local Notation d := (@coordinate_basis R k).
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Local Notation a := (@elliptic_form_value R H).
Local Notation op := (symmetric_operator_norm G.1 (fun z : R^o => Num.norm z)).

Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NY := (inner_norm hY).
Local Notation YT := (inner_metric_space hY).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f v := (is_measure_integral (mu W) (real_total_integrand f) v%:E).
Local Notation M W f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation sq f := (fun x => (N (f x))^+2).
Local Notation MH W f v := (M W f /\ I W (sq f) v).
Local Notation D f := (@current_map_differential R m k setT f).
Variables (A : X -> Form) (A0 : Form).
Hypothesis hB : forall p q, is_borel_function (fun x : E => (a (A x) p q : RT)).
Local Notation delta := (fun x => A0-A x).
Local Notation load f g phi := (fun x => dot (f x) (D phi x)+dotY (g x) (phi x)).
Local Notation pair A F phi := (fun x => a (A x) (F x) (D phi x)).

Local Notation NX := (inner_norm hX).
Local Notation MY W f v := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> YT)) /\
  I W (fun x => (NY (f x))^+2) v).
Local Notation err F L := (fun x : X => F x-L).
Local Notation Trace u F := (@giusti_10_32_flat_trace R n k u F).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation mean t F avg := (forall i j, I (Q t) (fun x => F x (e i) j) (avg i j*(t*(2*t)^+n))).

Variables c M0 eta : R.
Hypotheses (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= a A0 (r1 v w) (r1 v w))
  (hM0 : 0 < M0) (hEta : 0 < eta) (hEta1 : eta < 1)
  (hA0 : (op A0 <= M0%:E)%E).

Local Notation eqA r F f g := (forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
  I half (pair A F phi) s /\ I half (load f g phi) s).
Local Notation Cm F s b := (@giusti_10_13_half_cube_centred_moment R n k F s b).
Variables (outer alpha lambda L : R) (omega : R -> R).
Hypotheses (hOuter : 0 < outer) (hAlpha : 0 < alpha) (hAlpha1 : alpha <= 1)
  (hLambda : 0 < lambda) (hLamDim : lambda < m%:R+2*alpha) (hL : 0 <= L).
Hypotheses (hOmega : forall s, 0 < s -> s < outer -> 0 <= omega s <= L*real_power s alpha)
  (hFreeze : forall s, 0 < s -> s < outer -> forall x, Q s x ->
    (op (delta x) <= (omega s)%:E)%E)
  (hMod : forall eps, 0 < eps -> exists r, 0 < r /\
    forall s, 0 < s -> s < r -> omega s^+2 <= eps).

Theorem giusti_10_12_half_cube_gradient_campanato :
  exists beta r0 K : R, 0 < beta /\ beta < m%:R /\ lambda < beta+2*alpha /\
    0 < r0 /\ r0 < outer /\ 0 <= K /\
    forall (u g : X -> Y) (F f : X -> H) b0 B S,
      Trace u F -> MH (Q outer) F b0 -> 0 <= B -> 0 <= S ->
      (forall s, 0 < s -> s < outer -> eqA s F f g) ->
      (forall s, 0 < s -> s < outer -> exists q z,
        MH (Q s) f q /\ MY (Q s) g z /\ q+s^+2*z <= B*real_power s beta) ->
      (forall s, 0 < s -> s < outer -> exists Q0 q z,
        MH (Q s) (err f Q0) q /\ MY (Q s) g z /\ q+s^+2*z <= S*real_power s lambda) ->
      forall t, 0 < t -> t < r0 -> exists b,
        Cm F t b /\ 0 <= b <= K*(b0+B+S)*real_power t lambda.
Proof.
have [beta [hBeta [hBetaM hBetaLam]]] := @giusti_10_13_morrey_exponent R m%:R alpha lambda
  ltac:(by rewrite ltr0n) hLamDim.
have hOm0 s (hs : 0 < s) (hso : s < outer) := (andP (@hOmega s hs hso)).1.
have [rM [KM [hRM [hRMOut [hKM hMorrey]]]]] :=
  @giusti_10_10_half_cube_gradient_morrey R n k A A0 hB c M0 eta hc hRank hM0 hEta hEta1 hA0
    outer beta hBeta hBetaM hOuter omega hOm0 hFreeze hMod.
have [C [hC hOsc]] := @giusti_10_43_half_cube_variable_gradient_oscillation R n k A A0 hB c M0 eta
  hc hRank hM0 hEta hEta1 hA0.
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
move=> u g F f b0 B S hTrace hF hB0 hS hEq hData hMeanData.
pose cap (s : R) := Order.min s outer.
have hCap s : cap s <= outer by rewrite /cap ge_min lexx orbT.
have hCap0 s (hs : 0 < s) : 0 < cap s by rewrite /cap lt_min hs hOuter.
have hCapE s (hs : s <= outer) : cap s=s by rewrite /cap min_l.
have hRegular s (hs : 0 < s) : exists b, MH (Q (cap s)) F b /\ b <= b0.
  have hSub := @giusti_10_7_half_cube_nested R n (cap s) outer (hCap s).
  have [hMeas _] := @giusti_10_7_half_cube_volume R n (cap s) (hCap0 s hs).
  have [hF0 [b [hb hBD]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb
    (Q outer) (Q (cap s)) hSub hMeas F b0 hF.1 hF.2.
  by exists b.
have hCentred s : exists b, 0 < s -> Cm F (cap s) b /\ b <= b0.
  case: (ltP 0 s)=> hs; last by exists 0.
  have [b [hb hd]] := hRegular s hs.
  have hCapS := hCap0 s hs.
  pose v := cap s*(2*cap s)^+n.
  have hMass : 0 < v := mulr_gt0 hCapS (exprn_gt0 n (mulr_gt0 (ltr0n R 2) hCapS)).
  have hMassE : mu (Q (cap s)) setT=v%:E.
    by rewrite /measure_restrict setIT; exact: (@giusti_10_7_half_cube_volume R n (cap s) hCapS).2.
  have hZ : I (Q (cap s)) (sq (err F 0)) b.
    by apply: (measure_integral_graph_equivalent _ hb.2)=> x z; rewrite !real_total_integrand_graph subr0.
  have [avg [a [hA [ha hComp]]]] := @giusti_10_27_gradient_mean_comparison R m k E (mu (Q (cap s)))
    (hm (Q (cap s))) F v b 0 hMass hMassE hb.1 hZ.
  by exists a=> _; split; [exists avg | exact: le_trans hComp hd].
have [phi hPhi] := choice hCentred.
have hPos s (hs : 0 < s) : 0 <= phi s.
  have [avg [_ hI]] := (hPhi s hs).1.
  have h := @total_integral_nonnegative R E (mu (Q (cap s))) _ _ (hm (Q (cap s))) (fun x => sqr_ge0 _) hI.
  by rewrite lee_fin in h.
have hMono s t : 0 < t -> t <= s -> phi t <= phi s.
  move=> ht hts.
  have hs := lt_le_trans ht hts.
  have hts0 : cap t <= cap s.
    rewrite {2}/cap le_min; apply/andP; split; last exact: hCap.
    have ht0 : cap t <= t by rewrite /cap ge_min lexx.
    exact: le_trans ht0 hts.
  have [b [hb _]] := hRegular s hs.
  have [q [hq hQ]] := @giusti_10_13_half_cube_centred_moment_monotone R n k F (cap s) (cap t)
    (phi s) (hCap0 t ht) hts0 hb.1 (hPhi s hs).1.
  by rewrite (@giusti_10_13_half_cube_centred_moment_unique R n k F (cap t) (phi t) q
    (hCap0 t ht) (hPhi t ht).1 hq).
have hb0 : 0 <= b0 := le_trans (hPos r0 hr0) (hPhi r0 hr0).2.
pose J := KM*(b0+B).
have hJ : 0 <= J := mulr_ge0 hKM (addr_ge0 hb0 hB0).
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
  have [q [hq hB1]] := @hMorrey u g F f b0 B hTrace hF hB0 hEq hData s hs (lt_le_trans hs1 hr1M).
  have hPhiS := (hPhi s hs).1.
  rewrite (hCapE s (ltW hso)) in hPhiS.
  have [avg [_ hCen]] := hPhiS.
  have [Q0 [q0 [z0 [hq0 [hz0 hQ]]]]] := hMeanData s hs hso.
  have [avg0 [d0 [hAvg [hD0 hCapNew]]]] := @hOsc s t (omega s) hs ht hts
    (@hOm0 s hs hso) (@hFreeze s hs hso) u g F f Q0 (build avg) q (phi s) q0 z0
    hTrace hq hCen hq0 hz0 (@hEq s hs hso).
  have htPhi := (hPhi t ht).1.
  rewrite (hCapE t (ltW hto)) in htPhi.
  have hd0 : Cm F t d0 by exists avg0.
  have eD := @giusti_10_13_half_cube_centred_moment_unique R n k F t (phi t) d0 ht htPhi hd0.
  rewrite eD.
  apply: le_trans hCapNew _.
  have hDiv : 0 <= t/s := divr_ge0 (ltW ht) (ltW hs).
  rewrite (@real_power_natural_exponent R (t/s) m.+2 hDiv).
  apply: (@ler_wpM2l R C hC).
  rewrite -addrA.
  apply: lerD; first apply: lerD; first exact: lexx.
  - exact: (@ler_wpM2l R ((omega s)^+2) (sqr_ge0 _) _ _ (andP hB1).2).
  exact hQ.
move=> t ht ht0.
have htP := (hPhi t ht).1.
rewrite (hCapE t (ltW (lt_trans ht0 hr0Out))) in htP.
exists (phi t); split; first exact htP.
apply/andP; split; first exact: hPos.
have h := @hIter phi energy omega J S hJ hS hPos hMono hEnergy hOm hStep r0 t ht ht0 hr02.
rewrite (@real_power_division R t r0 lambda (ltW ht) hr0) in h.
have hPhi0 := (hPhi r0 hr0).2.
pose d := real_power t lambda.
have hd : 0 <= d := real_power_nonnegative t lambda.
have e0 : K2*(d*w*phi r0+C*(L^+2*J+S)*d) = K2*(w*phi r0+C*(L^+2*J+S))*d by ring.
rewrite -/d -/w e0 in h.
apply: le_trans h _.
apply: (@ler_wpM2r R d hd).
have ha0 : 0 <= w*phi r0+C*(L^+2*J+S) := addr_ge0 (mulr_ge0 hw (hPos r0 hr0))
  (mulr_ge0 hC (addr_ge0 (mulr_ge0 (sqr_ge0 L) hJ) hS)).
apply: le_trans (@ler_wpM2r R _ ha0 _ _ (ler_norm K2)) _.
have hBudget : w*phi r0+C*(L^+2*J+S) <= (w+C*W)*(b0+B+S).
  apply: le_trans (lerD (@ler_wpM2l R w hw _ _ hPhi0) (lexx _)) _.
  rewrite -subr_ge0.
  have eB : (w+C*W)*(b0+B+S)-(w*b0+C*(L^+2*J+S)) =
      w*(B+S)+C*(b0+B+L^+2*KM*S) by rewrite /W /J; ring.
  rewrite eB.
  exact: addr_ge0 (mulr_ge0 hw (addr_ge0 hB0 hS)) (mulr_ge0 hC
    (addr_ge0 (addr_ge0 hb0 hB0) (mulr_ge0 (mulr_ge0 (sqr_ge0 L) hKM) hS))).
have hFinal := @ler_wpM2l R (Num.norm K2) (normr_ge0 K2) _ _ hBudget.
have eFinal : K*(b0+B+S) = Num.norm K2*((w+C*W)*(b0+B+S)) by rewrite /K; ring.
by rewrite eFinal.
Qed.
End BoundaryGradientCampanato.
