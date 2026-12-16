(** Menne (2013), proof of Theorem 3.4, p. 724. Convert
    the L1 value estimate on a smaller ball to the corresponding
    pointwise derivative estimate for the homogeneous solution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness
  RealNormUP NormMetric Hom CoveringFamilyUP MetricClosedBalls RealMetricBackground CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms ConstantEllipticHarmonic ClassOneWeakHarmonic
  EllipticJetBallNorm EllipticJetCompactNorm EllipticGradientJetNorm
  EuclideanBallVolume RealPower RealPowerDivision RealPowerContinuity RealPowerHalfNatural
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralComparison MeasureAlmostUP MeasureAlmostBasic
  RestrictedIntegralIdentity AdmissibleDeformationRectifiableRestriction
  FiniteMeasureBoundedNorm MeasureIntegralGraphEquivalence
  SummableRealFunctionUP PartialExtendedOrderLoci RadialHolderExtensionPolar.
From Giusti2003 Require Import InteriorHarmonicSuccessorBound.
From Menne2013 Require Import InteriorHarmonicValueEstimate HarmonicValueJet.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHarmonicGradientEstimate.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NH := (inner_norm hH).
Local Notation NY := (inner_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B := (@metric_open_ball R T).
Local Notation K := (@metric_closed_ball R T).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W h b := (is_measure_integral (mu W) (real_total_integrand h) b%:E).
Variables (A : S_m H R^o 2) (c M : R).
Hypotheses (hcM : c <= M)
  (hM : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E)
  (hStrong : @is_strong_ellipticity_bound R m k A c).

Theorem menne_3_4_harmonic_gradient_pointwise_from_lone :
  exists C : R, 0 <= C /\
  forall (U : set X) (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (a : T) r j, 0 < r -> B a r `<=` U ->
    I (B a r) (fun x => NY (f x)) j ->
    forall x, K a (r/4) x ->
      NH (@current_map_differential R m k U f x) <= C*(r^+m.+1)^-1*j.
Proof.
have [C0 [hC0 hValue]] := @menne_3_4_harmonic_value_from_lone R n k A c M hcM hM hStrong.
have [C1 [hC1 hSuccessor]] := @giusti_10_31_interior_harmonic_successor_length_uniform R m k A c M hcM hM hStrong.
pose v0 := @euclidean_unit_ball_volume R m.
have hv0 : 0 < v0 := (euclidean_unit_ball_volumeE R m).2.
pose p := (m%:R/2:R).
pose C := 8*C1*C0*Num.sqrt v0*real_power 2 p.
have hC : 0 <= C by rewrite /C !mulr_ge0 ?ler0n ?sqrtr_ge0 ?real_power_nonnegative.
exists C; split; first exact hC.
move=> U f hHarm a r j hr hBU hI x hx.
pose s := r/2.
pose t := r/4.
have hs : 0 < s := divr_gt0 hr (ltr0n R 2).
have ht : 0 < t := divr_gt0 hr (ltr0n R 4).
have hsr : s < r by rewrite /s ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have e4 : (4:R) = 2*2 by ring.
have eS : s = 2*t.
  rewrite /s /t e4 invfM.
  have e : (2:R)*(r*(2^-1*2^-1))=(2*2^-1)*(r*2^-1) by ring.
  by rewrite e mulfV ?pnatr_eq0 // mul1r.
have hts : t < s by rewrite eS [2*t]mulrC mulr_natr mulr2n ltrDl.
have esub : s-t=t by rewrite eS [2*t]mulrC mulr_natr mulr2n addrK.
have hKsub : K a s `<=` U.
  by move=> y hy; exact: hBU y (le_lt_trans hy hsr).
have hUsub : B a s `<=` U by move=> y hy; exact: hKsub y (ltW hy).
have hxU : U x := hUsub x (le_lt_trans hx hts).
have hJ0 : 0 <= j.
  have h := @total_integral_nonnegative R T (mu (B a r)) _ _ (hm (B a r))
    (fun y => inner_norm_nonnegative hY (f y)) hI.
  by move: h; rewrite lee_fin.
pose Q := C0*(r^+m)^-1*j.
have hQ : 0 <= Q by rewrite /Q !mulr_ge0 // invr_ge0 exprn_ge0 ?ltW.
pose F := @elliptic_jet_ball_length R m k U f 0%N.
have hF0 y : 0 <= F y := sqrtr_ge0 _.
have hFQ y : B a s y -> F y <= Q.
  move=> hy; rewrite /F (@menne_3_4_harmonic_zero_jet_length R m k U f hHarm.1 y (hUsub y hy)).
  exact: (@hValue U f hHarm a r j hr hBU hI y (ltW hy)).
have [v hv] := @elliptic_jet_ball_finite_inside R m k U f a s 0%N hHarm.1 hKsub.
have [hvN hV] := @elliptic_jet_ball_finite_square_integral R m k U f hHarm.1 0%N a s v hUsub hv.
pose vol := v0*s^+m.
have hVol0 : 0 <= vol := mulr_ge0 (ltW hv0) (exprn_ge0 _ (ltW hs)).
have hVol : mu (B a s) setT=vol%:E.
  rewrite /measure_restrict setIT.
  have e : B a s=[set y : T | `|y-a| < s].
    by apply/seteqP; split=> y; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have hV2 := (@restricted_integral_zero_extension_iff R T Leb hLeb (B a s) _ _
  (@elliptic_open_ball_measurable R m a s)).2 hV.
have hConst0 := @finite_measure_constant_integral R T (mu (B a s)) (hm (B a s)) vol (Q^+2) hVol.
have hConst : I (B a s) (fun _ : T => Q^+2) (Q^+2*vol).
  apply: (measure_integral_graph_equivalent _ hConst0)=> y z.
  by rewrite real_total_integrand_graph.
have hSq : v^+2 <= Q^+2*vol.
  suff hE : ((v^+2)%:E <= (Q^+2*vol)%:E)%E by move: hE; rewrite lee_fin.
  apply: (@measure_integral_monotone R T (mu (B a s)) (hm (B a s)) _ _ _ _ hV2 hConst).
  apply: (@measure_almost_everywhere_mono R T (mu (B a s)) (hm (B a s)) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb (B a s)))=> y hy.
  exists ((F y)^+2)%:E,(Q^+2)%:E.
  by rewrite !real_total_integrand_graph lee_fin (ler_sqr (hF0 y) hQ) hFQ.
have hL : v <= Q * Num.sqrt vol.
  by rewrite -(ler_sqr hvN (mulr_ge0 hQ (sqrtr_ge0 vol))) exprMn (sqr_sqrtr hVol0).
have hN : (@elliptic_jet_ball_l2_norm R m k U f 0%N a s <= v%:E)%E by rewrite hv lexx.
have hP := @hSuccessor U f hHarm a t s 0%N v ht hts hvN hUsub hN x hx.
rewrite esub sqrtr1 mul1r (@elliptic_first_jet_length_gradient R m k U f hHarm.1 x hxU) in hP.
have hK : 0 <= (2/t) * (C1*real_power t (-p)).
  exact: (mulr_ge0 (divr_ge0 (ler0n R 2) (ltW ht)) (mulr_ge0 hC1 (real_power_nonnegative _ _))).
have hPt := le_trans hP (ler_wpM2l hK hL).
have eSqrt : Num.sqrt vol=Num.sqrt v0*real_power s p.
  rewrite /vol sqrtrM ?ltW // /p real_power_half_natural //.
  congr (Num.sqrt v0 * _).
  have hm0 : 0 <= s^+m := exprn_ge0 _ (ltW hs).
  have hR0 : 0 <= (Num.sqrt s)^+m := exprn_ge0 _ (sqrtr_ge0 s).
  apply/eqP; rewrite eq_le -(ler_sqr (sqrtr_ge0 _) hR0) -(ler_sqr hR0 (sqrtr_ge0 _)).
  by rewrite (sqr_sqrtr hm0) -exprM mulnC exprM (sqr_sqrtr (ltW hs)) lexx.
have ePower : real_power t (-p) * real_power s p=real_power 2 p.
  rewrite real_power_negative_exponent // mulrC -real_power_division ?ltW //.
  by rewrite eS -mulrA mulfV ?gt_eqF // mulr1.
have eT : 2/t = 8*r^-1 by rewrite /t invfM invrK; ring.
rewrite eT eSqrt in hPt.
have e : 8*r^-1*(C1*real_power t (-p))*(Q*(Num.sqrt v0*real_power s p)) =
    8*C1*C0*Num.sqrt v0*(real_power t (-p)*real_power s p)*((r^+m)^-1*r^-1)*j
  by rewrite /Q; ring.
rewrite e ePower -invfM -exprSr /C in hPt.
exact hPt.
Qed.
End InteriorHarmonicGradientEstimate.
