(** Menne (2013), proof of Theorem 3.4, p. 724. Use
    Federer's checked centred estimate for a smooth homogeneous
    solution to bound its values by the original L1 integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness
  RealNormUP NormMetric Hom CoveringFamilyUP MetricClosedBalls RealMetricBackground
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms ConstantEllipticHarmonic ClassOneWeakHarmonic
  EllipticJetBallNorm EllipticJetCompactNorm SobolevHilbertDifferential EllipticLocalMeasurability
  EuclideanBallVolume RealPower RealPowerContinuity RealPowerNaturalHausdorff RealPowerSuccessor
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralComparison MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic
  RestrictedIntegralIdentity RestrictedTotalLone TotalScalarCutoff AdmissibleDeformationRectifiableRestriction
  SummableRealFunctionUP SummableRealArithmetic PartialExtendedOrderLoci RadialHolderExtensionPolar.
From Giusti2003 Require Import InteriorHarmonicLengthBound.
From Menne2013 Require Import InteriorQuadraticLoneEstimate HarmonicValueJet.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHarmonicValueEstimate.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GH := (inner_norm_real_norm hH).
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

Theorem menne_3_4_harmonic_value_from_lone :
  exists C : R, 0 <= C /\
  forall (U : set X) (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (a : T) r j, 0 < r -> B a r `<=` U ->
    I (B a r) (fun x => inner_norm hY (f x)) j ->
    forall x, K a (r/2) x ->
      inner_norm hY (f x) <= C*(r^+m)^-1*j.
Proof.
have [C0 [hC0 hEstimate]] := @giusti_10_30_interior_harmonic_length_uniform R m k A c M hcM hM hStrong.
pose C1 := C0^+2 * (2:R)^+m.
pose C := C1*(16:R)^+m.
have hC1 : 0 <= C1 by rewrite /C1 mulr_ge0 ?sqr_ge0 ?exprn_ge0 ?ler0n.
have hC : 0 <= C by rewrite /C mulr_ge0 // exprn_ge0 ?ler0n.
exists C; split; first exact hC.
move=> U f hHarm a r j hr hBU hI x hx.
pose F := @elliptic_jet_ball_length R m k U f 0%N.
pose J := @elliptic_jet_ball_l2_norm R m k U f 0%N.
have hF0 y : 0 <= F y := sqrtr_ge0 _.
have hFval y : U y -> F y=inner_norm hY (f y).
  exact: (@menne_3_4_harmonic_zero_jet_length R m k U f hHarm.1 y).
have hJ0 : 0 <= j.
  have e := @total_integral_nonnegative R T (mu (B a r)) _ _ (hm (B a r))
    (fun y => inner_norm_nonnegative hY (f y)) hI.
  by move: e; rewrite lee_fin.
have hU0 : I (B a r) F j.
  apply: (@measure_integral_almost_equal R T (mu (B a r)) (hm (B a r)) _ _ _ hI).
  apply: (@measure_almost_everywhere_mono R T (mu (B a r)) (hm (B a r)) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb (B a r)))=> y hy.
  exists (F y)%:E; by rewrite !real_total_integrand_graph (hFval y (hBU y hy)); split.
have hQuad (b : T) s Q : 0 < s -> K b s `<=` B a r ->
    (forall y, B b s y -> F y <= Q) -> (F b)^+2 <= C1*(s^+m)^-1*Q*j.
  move=> hs hSub hBound.
  have hBsub : B b s `<=` B a r by move=> y hy; exact: hSub y (ltW hy).
  have hKsub : K b s `<=` U := subset_trans hSub hBU.
  have hUsub : B b s `<=` U := subset_trans hBsub hBU.
  have [v hv] := @elliptic_jet_ball_finite_inside R m k U f b s 0%N hHarm.1 hKsub.
  have [hv0 hSq] := @elliptic_jet_ball_finite_square_integral R m k U f hHarm.1 0%N b s v hUsub hv.
  have hmBs := @elliptic_open_ball_measurable R m b s.
  have hSqI := (@restricted_integral_zero_extension_iff R T Leb hLeb (B b s) _ _ hmBs).2 hSq.
  have eMu : measure_restrict (mu (B a r)) (B b s)=mu (B b s).
    apply: funext=> S; rewrite /measure_restrict.
    congr (Leb _); apply/seteqP; split=> y; first by move=> [].
    by move=> [hy hS]; split; [exact: hBsub | split].
  have hMs : measure_measurable (mu (B a r)) (B b s).
    exact: (@measure_restrict_measurable R T Leb (B a r) _ hmBs).
  have hCut : I (B a r) (total_scalar_cutoff (B b s) (fun y => (F y)^+2)) (v^+2).
    apply: (@restricted_real_integral_cutoff_iff R T (mu (B a r)) (hm (B a r)) _
      (fun y => (F y)^+2) _ hMs).1.
    by rewrite eMu.
  have hQ0 : 0 <= Q.
    have hb0 : B b s b by change (mdist b b < s); rewrite mdistxx.
    exact: le_trans (hF0 b) (hBound b hb0).
  have hMajor := @real_total_integral_scale R T (mu (B a r)) (hm (B a r)) F j Q hU0.
  have hL y : (total_scalar_cutoff (B b s) (fun z => (F z)^+2) y <= Q*F y)%R.
    case: (pselect (B b s y))=> hy.
    - rewrite total_scalar_cutoff_on //.
      change ((F y * F y) <= Q*F y); exact: (ler_wpM2r (hF0 y) (hBound y hy)).
    by rewrite total_scalar_cutoff_off // mulr_ge0.
  have hV : v^+2 <= Q*j.
    suff he : ((v^+2)%:E <= (Q*j)%:E)%E by move: he; rewrite lee_fin.
    apply: (@measure_integral_monotone R T (mu (B a r)) (hm (B a r)) _ _ _ _ hCut hMajor).
    apply: (@measure_almost_everywhere_mono R T (mu (B a r)) (hm (B a r)) setT _ _
      (measure_almost_everywhere_true (hm (B a r))))=> y _.
    exists (total_scalar_cutoff (B b s) (fun z => (F z)^+2) y)%:E,(Q*F y)%:E.
    by rewrite /partial_extended_le_locus !real_total_integrand_graph lee_fin; split=> //; split=> //.
  have hs2 : 0 < s/2 := divr_gt0 hs (ltr0n R 2).
  have hsL : s/2 < s by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
  have hbK : K b (s/2) b by change (mdist b b <= s/2); rewrite mdistxx ltW.
  have hN : (J b s <= v%:E)%E by rewrite /J hv lexx.
  have hPoint := @hEstimate U f hHarm b (s/2) s 0%N v hs2 hsL hv0 hUsub hN b hbK.
  have eTwo : (2:R)^-1+2^-1 = 1.
    apply: (mulfI (lt0r_neq0 (ltr0n R 2))).
    by rewrite mulrDr !mulfV ?pnatr_eq0 // mulr1.
  have ePlus : s/2+s/2=s by rewrite -mulrDr eTwo mulr1.
  have eS : s-s/2 = s/2 by rewrite -{1}ePlus addrK.
  rewrite eS in hPoint.
  pose p : R := -(m%:R/2).
  have hPower : (real_power (s/2) p)^+2 = (2:R)^+m*(s^+m)^-1.
    have ep : p+p= -(m%:R:R).
      by rewrite /p -opprD -mulrDr eTwo mulr1.
    rewrite expr2 -real_power_add_exponents_positive // ep real_power_negative_exponent //
      real_power_natural_exponent ?ltW // exprMn exprVn invfM invrK mulrC.
    by [].
  have hBig : 0 <= C0*real_power (s/2) p*v by rewrite !mulr_ge0 // real_power_nonnegative.
  have hSqPt : (F b)^+2 <= (C0*real_power (s/2) p*v)^+2 by rewrite (ler_sqr (hF0 b) hBig).
  rewrite !exprMn hPower /C1 in hSqPt *.
  have e : C0^+2 * (2^+m*(s^+m)^-1) * v^+2 = C0^+2 * 2^+m * (s^+m)^-1 * v^+2 by ring.
  rewrite e in hSqPt.
  apply: le_trans hSqPt _.
  have hInv : 0 <= (s^+m)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
  by move: (ler_wpM2l (mulr_ge0 hC1 hInv) hV); rewrite /C1 !mulrA.
have hCont (y : T) : B a r y -> {for y, continuous (fun z : T => (F z : R^o))}.
  move=> hy; exact: (@menne_3_4_harmonic_zero_jet_continuous R m k U f hHarm.1 y (hBU y hy)).
have hDer := @menne_3_4_lone_pointwise_from_quadratic R n a r C1 j hr hC1 hJ0 F hCont
  (fun y _ => hF0 y) hQuad x hx.
have hxB : B a r x.
  apply: le_lt_trans hx _.
  by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
rewrite -(hFval x (hBU x hxB)) /C.
by move: hDer; rewrite exprMn exprVn mulrA.
Qed.
End InteriorHarmonicValueEstimate.
