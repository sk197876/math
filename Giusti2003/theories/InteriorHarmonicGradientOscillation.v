(** Giusti (2003), section 10.2, (10.29), pp. 357–358.
    In the interior subtract the arbitrary affine comparison, apply the
    Lipschitz estimate to all directional derivatives, and compare the
    mean with the gradient at the centre of the ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanCoordinateTopology FiniteCoordinates
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness Hom CoveringFamilyUP MetricClosedBalls
  NormDifferentialUP NormClassZeroArithmetic NormRegularity NormRegularityOperations
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms ConstantEllipticHarmonic
  EllipticDirectionalDerivative EllipticLocalMeasurability EllipticTestGradient
  EllipticL2 EllipticFiniteTestIntegrals ClassOneWeakHarmonic RegularityHomColumns
  CurrentMapDifferential MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasureIntegralAlmostEquality MeasureIntegralGraphEquivalence SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP RadialHolderExtensionPolar
  RealPower RealPowerNaturalHausdorff RealPowerSuccessor RealPowerContinuity.
From Giusti2003 Require Import BoundarySquareRestriction BoundaryGradientMeanComparison DirichletGradientAssembly.
From Giusti2003 Require Import InteriorAffineHarmonicComparison InteriorHarmonicValueLipschitz
  InteriorHarmonicColumnLtwo BoundaryBoundedVolumeMoments.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorUniformHarmonicGradientOscillation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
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
Local Notation YT := (inner_metric_space hY).
Variables (A : S_m H R^o 2) (c M : R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Hypotheses (hcM : c <= M)
  (hM : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E)
  (hStrong : @is_strong_ellipticity_bound R m k A c).
Local Notation D U f := (@current_map_differential R m k U f).
Local Notation e := (@coordinate_basis R m).
Local Notation B b t := (metric_open_ball b t).
Local Notation hmu b t := (measure_restrict_is_measure hm (B b t)).
Local Notation mu b t := (measure_restrict Leb (B b t)).
Local Notation I b t f b0 := (is_measure_integral (mu b t) (real_total_integrand f) b0%:E).
Local Notation mass t := (euclidean_unit_ball_volume R m*t^+m).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation exponent := (-((m%:R:R)/2)-1).

Theorem giusti_10_29_interior_harmonic_gradient_oscillation_uniform :
  exists K : R, 0 <= K /\ forall (U : set X) (hOpen : forall x, U x -> norm_domain_interior NX U x)
    (hUM : measure_measurable Leb (U : set E)) (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (b : E) rho t a (L : H),
    0 < t -> t <= rho -> B b rho `<=` [set x : E | U x] ->
    I b rho (fun x => (NH (D U f x-L))^+2) a ->
    exists avg d, (forall i j, I b t (fun x => D U f x (e i) j) (avg i j*mass t)) /\
      I b t (fun x => (NH (D U f x-build avg))^+2) d /\
      0 <= d <= K*(t/rho)^+m.+2*a.
Proof.
have [C [hC hLip]] := @giusti_10_31_interior_harmonic_value_lipschitz_uniform R m k A c M hcM hM hStrong.
pose V := euclidean_unit_ball_volume R m.
pose K0 := m%:R*C^+2*V*(2:R)^+m.+2.
pose K := Num.max K0 ((2:R)^+m.+2).
have hV := (euclidean_unit_ball_volumeE R m).2.
have hK0 : 0 <= K0 := mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R m) (sqr_ge0 C)) (ltW hV)) (exprn_ge0 _ (ler0n R 2)).
have hKc : K0 <= K by rewrite /K le_max lexx.
have hK2 : (2:R)^+m.+2 <= K by rewrite /K le_max lexx orbT.
exists K; split; first exact: le_trans hK0 hKc.
move=> U hOpen hUM f hHarm b rho t a L ht htR hU hA.
have hR := lt_le_trans ht htR.
have htR0 : B b t `<=` B b rho by move=> x hx; exact: lt_le_trans hx htR.
have htU : B b t `<=` [set x : E | U x] by move=> x hx; exact: hU x (htR0 x hx).
have hMass0 : 0 < mass t := mulr_gt0 hV (exprn_gt0 _ ht).
have hMass : mu b t setT = (mass t)%:E.
  by rewrite /measure_restrict setIT; exact: elliptic_open_ball_measure ht.
have hF := @elliptic_restricted_continuous_field_measurable R m H _ hH U (B b t) (D U f)
  htU (@elliptic_gradient_hilbert_continuous R m k U f (hHarm.1 1%N)).
have ha : 0 <= a.
  have h := @total_integral_nonnegative R E (mu b rho) _ _ (hmu b rho) (fun x => sqr_ge0 _) hA.
  by rewrite lee_fin in h.
have hPos : 0 <= (t/rho)^+m.+2*a := mulr_ge0 (exprn_ge0 _ (divr_ge0 (ltW ht) (ltW hR))) ha.
pose w := fun x => f x-L x.
have [hw eW] := @giusti_10_29_interior_affine_harmonic_comparison R m k U hOpen hUM A f L hHarm.
have hAW : I b rho (fun x => (NH (D U w x))^+2) a.
  apply: (@measure_integral_almost_equal R E (mu b rho) (hmu b rho) _ _ _ hA).
  apply: (@measure_almost_everywhere_mono R E (mu b rho) (hmu b rho) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hm (B b rho)))=> x hx.
  by exists ((NH (D U w x))^+2)%:E; rewrite !real_total_integrand_graph (eW x (hU x hx)).
have hNonnegative d : I b t (fun x => (NH (D U f x-build d.1))^+2) d.2 -> 0 <= d.2.
  move=> hd; have h := @total_integral_nonnegative R E (mu b t) _ _ (hmu b t) (fun x => sqr_ge0 _) hd.
  by rewrite lee_fin in h.
case: (leP t (rho/2))=> hHalf; last first.
  have hWM := @elliptic_restricted_continuous_field_measurable R m H _ hH U (B b rho) (D U w)
    hU (@elliptic_gradient_hilbert_continuous R m k U w (hw.1 1%N)).
  have [_ [d [hd hda]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hm
    (B b rho) (B b t) htR0 (@elliptic_open_ball_measurable R m b t) (D U w) a hWM hAW.
  have hDL : I b t (fun x => (NH (D U f x-L))^+2) d.
    apply: (@measure_integral_almost_equal R E (mu b t) (hmu b t) _ _ _ hd).
    apply: (@measure_almost_everywhere_mono R E (mu b t) (hmu b t) _ _ _
      (@measure_restrict_almost_everywhere_set R E Leb hm (B b t)))=> x hx.
    by exists ((NH (D U w x))^+2)%:E; rewrite !real_total_integrand_graph (eW x (htU x hx)).
  have [avg [q [hAvg [hq hqd]]]] := @giusti_10_27_gradient_mean_comparison R m k E (mu b t) (hmu b t) (D U f)
    (mass t) d L hMass0 hMass hF hDL.
  exists avg,q; split; first exact hAvg.
  split; first exact hq.
  rewrite (hNonnegative (avg,q) hq) /=; apply: le_trans (le_trans hqd hda) _.
  have hRatio : 1 <= 2*(t/rho).
    have he : 2*(t/rho)=(t*2)/rho by ring.
    rewrite he (ler_pdivlMr _ _ hR) mul1r.
    by move: (ltW hHalf); rewrite (ler_pdivrMr _ _ (ltr0n R 2)).
  have hOne := lerXn2r m.+2 ler01 (le_trans ler01 hRatio) hRatio.
  rewrite expr1n (exprMn m.+2 (2:R) (t/rho)) in hOne.
  have hOneK := le_trans hOne (@ler_wpM2r R _ (exprn_ge0 _ (divr_ge0 (ltW ht) (ltW hR))) _ _ hK2).
  have hBound := @ler_wpM2r R a ha _ _ hOneK.
  by rewrite mul1r in hBound.
pose s := rho/2.
have hs := lt_le_trans ht hHalf.
have hsR : s < rho by rewrite /s; lra.
have eGap : rho-s=s by rewrite /s; lra.
have hb : B b t b by rewrite /metric_open_ball /= inner_metric_distanceE subrr inner_norm0.
have hBU := htU b hb.
pose vi i := @elliptic_directional_derivative R m k U (e i) w.
pose W := C*real_power s exponent*Num.sqrt a*t.
have hW : 0 <= W := mulr_ge0 (mulr_ge0 (mulr_ge0 hC (real_power_nonnegative _ _)) (sqrtr_ge0 _)) (ltW ht).
have hEach i : exists q, I b t (fun x => (NY (vi i x-vi i b))^+2) q /\ 0 <= q <= W^+2*mass t.
  have [hvi hNorm] := @giusti_10_29_interior_harmonic_column_ltwo R m k U A w hw b rho a hU hAW i.
  have hD := @hLip U (vi i) hvi b s rho (Num.sqrt a) hs hsR (sqrtr_ge0 _) hU hNorm.
  have hvC := @norm_class_continuous R X Y NX NY GX GY U (vi i) 0%N (hvi.1 0%N).
  have hCC := @norm_class_zero_constant R X Y NX NY GY U (vi i b) hOpen.
  have hC0 := @norm_class_zero_subtract R X Y NX NY GY U (vi i) (fun _ => vi i b) hvC hCC.
  have hMeas := @elliptic_restricted_continuous_field_measurable R m Y _ hY U (B b t)
    (fun x => vi i x-vi i b) htU hC0.
  apply: (@giusti_10_63_bounded_volume_square_moment R E Y _ hY (mu b t) (hmu b t)
    (mass t) W (fun x => vi i x-vi i b) hW hMass hMeas).
  apply: (@measure_almost_everywhere_mono R E (mu b t) (hmu b t) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hm (B b t)))=> x hx.
  have hxs : metric_closed_ball b s x := ltW (lt_le_trans hx hHalf).
  have hbs : metric_closed_ball b s b by rewrite /metric_closed_ball /= inner_metric_distanceE subrr inner_norm0; exact: ltW hs.
  have hd := hD x b hxs hbs.
  rewrite eGap in hd.
  have hDist : NX (x-b) <= t.
    apply: ltW; move: hx; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
  exact: le_trans hd (@ler_wpM2l R _ (mulr_ge0 (mulr_ge0 hC (real_power_nonnegative _ _)) (sqrtr_ge0 _)) _ _ hDist).
have [q hq] := choice hEach.
have hSum := @elliptic_finite_test_integrals_sum R E (mu b t) (hmu b t) 'I_m _ _ (fun i => (hq i).1).
have hCen : I b t (fun x => (NH (D U f x-D U f b))^+2) (\sum_i q i).
  apply: (@measure_integral_almost_equal R E (mu b t) (hmu b t) _ _ _ hSum).
  apply: (@measure_almost_everywhere_mono R E (mu b t) (hmu b t) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hm (B b t)))=> x hx.
  exists ((NH (D U f x-D U f b))^+2)%:E.
  rewrite !real_total_integrand_graph; split; last by [].
  congr (_%:E); rewrite regularity_hom_norm_square_columns.
  apply: eq_bigr=> i _.
  rewrite /vi (@elliptic_directional_derivativeE R m k U (e i) w x (htU x hx))
    (@elliptic_directional_derivativeE R m k U (e i) w b hBU).
  by rewrite (eW x (htU x hx)) (eW b hBU) opprB addrA subrK.
have [avg [d [hAvg [hd hD]]]] := @giusti_10_27_gradient_mean_comparison R m k E (mu b t) (hmu b t) (D U f)
  (mass t) (\sum_i q i) (D U f b) hMass0 hMass hF hCen.
exists avg,d; split; first exact hAvg.
split; first exact hd.
rewrite (hNonnegative (avg,d) hd) /=; apply: le_trans hD _.
have hS : \sum_i q i <= m%:R*(W^+2*mass t).
  have e0 : m%:R*(W^+2*mass t) = \sum_(i < m) W^+2*mass t by rewrite sumr_const card_ord mulr_natl.
  rewrite e0; apply: ler_sum=> i _; exact: (andP (hq i).2).2.
apply: le_trans hS _.
have ePow : (real_power s exponent)^+2 = (s^+m.+2)^-1.
  have eExpo : exponent+exponent = -(m.+2%:R:R).
    rewrite -[m.+2%:R]natr1 -[m.+1%:R]natr1; lra.
  rewrite expr2 -real_power_add_exponents_positive // eExpo real_power_negative_exponent //.
  by rewrite real_power_natural_exponent // ltW.
have eRat : t/s = 2*(t/rho) by rewrite /s; field; rewrite gt_eqF.
have eMoment : m%:R*(W^+2*mass t) = K0*(t/rho)^+m.+2*a.
  rewrite /W /K0 !exprMn ePow sqr_sqrtr // -/V.
  have eT : t^+2*t^+m = t^+m.+2 by rewrite -exprD add2n.
  have eP : t^+m.+2*(s^+m.+2)^-1 = (2:R)^+m.+2*(t/rho)^+m.+2.
    by rewrite -exprVn -exprMn eRat exprMn.
  have e0 : m%:R*(C^+2*(s^+m.+2)^-1*a*t^+2*(V*t^+m)) =
      m%:R*C^+2*V*(t^+2*t^+m*(s^+m.+2)^-1)*a by ring.
  by rewrite e0 eT eP !exprMn; ring.
rewrite eMoment.
have hRatio0 : 0 <= (t/rho)^+m.+2 := exprn_ge0 _ (divr_ge0 (ltW ht) (ltW hR)).
have hCap := @ler_wpM2r R ((t/rho)^+m.+2) hRatio0 _ _ hKc.
exact: (@ler_wpM2r R a ha _ _ hCap).
Qed.
End InteriorUniformHarmonicGradientOscillation.

Section InteriorHarmonicGradientOscillation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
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
Local Notation YT := (inner_metric_space hY).
Variables (U : set X) (A : S_m H R^o 2) (c M : R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Hypotheses (hOpen : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set E)) (hcM : c <= M)
  (hM : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E)
  (hStrong : @is_strong_ellipticity_bound R m k A c).
Local Notation D f := (@current_map_differential R m k U f).
Local Notation e := (@coordinate_basis R m).
Local Notation B b t := (metric_open_ball b t).
Local Notation hmu b t := (measure_restrict_is_measure hm (B b t)).
Local Notation mu b t := (measure_restrict Leb (B b t)).
Local Notation I b t f b0 := (is_measure_integral (mu b t) (real_total_integrand f) b0%:E).
Local Notation mass t := (euclidean_unit_ball_volume R m*t^+m).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation exponent := (-((m%:R:R)/2)-1).

Theorem giusti_10_29_interior_harmonic_gradient_oscillation :
  exists K : R, 0 <= K /\ forall (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (b : E) rho t a (L : H),
    0 < t -> t <= rho -> B b rho `<=` [set x : E | U x] ->
    I b rho (fun x => (NH (D f x-L))^+2) a ->
    exists avg d, (forall i j, I b t (fun x => D f x (e i) j) (avg i j*mass t)) /\
      I b t (fun x => (NH (D f x-build avg))^+2) d /\
      0 <= d <= K*(t/rho)^+m.+2*a.
Proof.
have [K [hK hEstimate]] := @giusti_10_29_interior_harmonic_gradient_oscillation_uniform R m k A c M hcM hM hStrong.
exists K; split; first exact hK.
exact: (@hEstimate U hOpen hUM).
Qed.

End InteriorHarmonicGradientOscillation.
