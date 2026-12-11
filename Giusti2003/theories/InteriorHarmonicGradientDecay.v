(** Giusti (2003), section 10.2, (10.28), pp. 357–358.
    Interior homogeneous gradient decay. The full balls use the
    centre estimate in Federer 5.2.5. For comparable radii the
    restriction estimate gives the same power after enlarging the constant. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness Hom CoveringFamilyUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms ConstantEllipticHarmonic
  EllipticJetBallNorm EllipticGradientJetNorm EllipticLocalMeasurability EllipticTestGradient
  EllipticL2 SobolevSquareIntegral EllipticL2SquaredIntegral ClassOneWeakHarmonic
  CurrentMapDifferential EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasureIntegralAlmostEquality MeasureIntegralGraphEquivalence SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP MeasurableGraphEquivalence PartialNormPower
  RadialHolderExtensionPolar RealPower RealPowerNaturalHausdorff ExtendedPositivePower.
From Giusti2003 Require Import BoundarySquareRestriction.
From Giusti2003 Require Import InteriorHarmonicMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma giusti_10_28_ltwo_norm_of_square_moment (R : realType) (E : choiceType)
    (H : lmodType R) (dot : H -> H -> R) (hH : is_inner_product dot)
    (mu : set E -> \bar R) (hm : is_measure mu) (F : E -> inner_metric_space hH) b :
  is_measure_measurable_function mu (partial_function_total F) ->
  is_measure_integral mu (real_total_integrand (fun x => (inner_norm hH (F x))^+2)) b%:E ->
  0 <= b /\ elliptic_l2_norm mu (partial_function_total F) = (Num.sqrt b)%:E.
Proof.
move=> hF hI.
have hb : 0 <= b.
  have h := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (inner_norm hH (F x))) hI.
  by rewrite lee_fin in h.
split; first exact hb.
have hQ : is_measure_integral mu (partial_norm_power (inner_norm hH) 2 (partial_function_total F)) b%:E.
  apply: (measure_integral_graph_equivalent _ hI)=> x z.
  rewrite real_total_integrand_graph; split.
  - move=> <-; exists (F x); split; first by [].
    by rewrite (real_power_natural_exponent 2%N (inner_norm_nonnegative hH (F x))).
  move=> [v [hv <-]]; change (F x=v) in hv.
  by rewrite -hv (real_power_natural_exponent 2%N (inner_norm_nonnegative hH (F x))).
rewrite (@elliptic_l2_norm_of_integral R E mu H dot hH (partial_function_total F) b%:E hm hF hQ).
by rewrite /extended_positive_power sobolev_square_root_power.
Qed.

Section InteriorUniformHarmonicGradientDecay.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation T := (inner_metric_space hH).
Variables (A : S_m H R^o 2) (c M : R).
Hypotheses (hcM : c <= M)
  (hM : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E)
  (hStrong : @is_strong_ellipticity_bound R m k A c).
Local Notation D U f := (@current_map_differential R m k U f).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation B b t := (metric_open_ball b t).
Local Notation hmu b t := (measure_restrict_is_measure hm (B b t)).
Local Notation mu b t := (measure_restrict Leb (B b t)).
Local Notation I b t f a := (is_measure_integral (mu b t) (real_total_integrand f) a%:E).
Local Notation MF b t F := (is_measure_measurable_function (mu b t) (partial_function_total (F : E -> T))).

Theorem giusti_10_28_interior_harmonic_gradient_decay_uniform :
  exists K : R, 0 <= K /\ forall (U : set X) (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (b : E) rho t a,
    0 < t -> t <= rho -> B b rho `<=` [set x : E | U x] ->
    I b rho (fun x => (NH (D U f x))^+2) a ->
    exists d, MF b t (D U f) /\ I b t (fun x => (NH (D U f x))^+2) d /\
      0 <= d <= K*(t/rho)^+m*a.
Proof.
have [C [hC hDecay]] := @giusti_10_30_interior_harmonic_moment_uniform R m k A c M hcM hM hStrong.
pose K := Num.max C ((2:R)^+m).
have hKc : C <= K by rewrite /K le_max lexx.
have hK2 : (2:R)^+m <= K by rewrite /K le_max lexx orbT.
exists K; split; first exact: le_trans hC hKc.
move=> U f hHarm b rho t a ht htR hU hA.
have hR := lt_le_trans ht htR.
have hSub : B b t `<=` B b rho by move=> x hx; exact: lt_le_trans hx htR.
have hF := @elliptic_restricted_continuous_field_measurable R m H _ hH U (B b rho) (D U f)
  hU (@elliptic_gradient_hilbert_continuous R m k U f (hHarm.1 1%N)).
have [ha hL] := @giusti_10_28_ltwo_norm_of_square_moment R E H _ hH
  (mu b rho) (hmu b rho) (D U f) a hF hA.
have hMeas := @elliptic_open_ball_measurable R m b t.
have [hFt [d0 [hD0 hDa]]] := @giusti_10_3_square_moment_restrict R E H _ hH
  Leb hm (B b rho) (B b t) hSub hMeas (D U f) a hF hA.
have ha0 : 0 <= (t/rho)^+m*a := mulr_ge0 (exprn_ge0 _ (divr_ge0 (ltW ht) (ltW hR))) ha.
case: (leP t (rho/2))=> hHalf.
- have hJ : (@elliptic_jet_ball_l2_norm R m k U f 1%N b rho <= (Num.sqrt a)%:E)%E.
    rewrite (@elliptic_first_jet_ball_gradient_norm R m k U f hHarm.1 b rho hU).
    by change (elliptic_l2_norm (mu b rho) (partial_function_total (D U f : E -> T)) <= (Num.sqrt a)%:E)%E; rewrite hL.
  have [d [hd /andP[hd0 hdC]]] := @hDecay U f hHarm b rho t 1%N (Num.sqrt a) ht hHalf (sqrtr_ge0 _) hU hJ.
  exists d; split; first exact hFt.
  split.
  + apply: (@measure_integral_almost_equal R E (mu b t) (hmu b t) _ _ _ hd).
    apply: (@measure_almost_everywhere_mono R E (mu b t) (hmu b t) _ _ _
      (@measure_restrict_almost_everywhere_set R E Leb hm (B b t)))=> x hx.
    exists ((NH (D U f x))^+2)%:E.
    by rewrite !real_total_integrand_graph (@elliptic_first_jet_length_gradient R m k U f hHarm.1 x (hU x (hSub x hx))).
  + rewrite hd0 /=; rewrite sqr_sqrtr // in hdC.
    apply: le_trans hdC _.
    rewrite -!mulrA.
    exact: (@ler_wpM2r R _ ha0 _ _ hKc).
exists d0; split; first exact hFt.
split; first exact hD0.
have hd0 : 0 <= d0.
  have h := @total_integral_nonnegative R E (mu b t) _ _ (hmu b t) (fun x => sqr_ge0 _) hD0.
  by rewrite lee_fin in h.
rewrite hd0 /=; apply: le_trans hDa _.
have hRatio : 1 <= 2*(t/rho).
  have he : 2*(t/rho)=(t*2)/rho by ring.
  rewrite he (ler_pdivlMr _ _ hR) mul1r.
  by move: (ltW hHalf); rewrite (ler_pdivrMr _ _ (ltr0n R 2)).
have hOne := lerXn2r m ler01 (le_trans ler01 hRatio) hRatio.
rewrite expr1n (exprMn m (2:R) (t/rho)) in hOne.
have hOneK := le_trans hOne (@ler_wpM2r R _ (exprn_ge0 _ (divr_ge0 (ltW ht) (ltW hR))) _ _ hK2).
have hBound := @ler_wpM2r R a ha _ _ hOneK.
by rewrite mul1r in hBound.
Qed.
End InteriorUniformHarmonicGradientDecay.

Section InteriorHarmonicGradientDecay.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation T := (inner_metric_space hH).
Variables (U : set X) (A : S_m H R^o 2) (c M : R).
Hypotheses (hcM : c <= M)
  (hM : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E)
  (hStrong : @is_strong_ellipticity_bound R m k A c).
Local Notation D f := (@current_map_differential R m k U f).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation B b t := (metric_open_ball b t).
Local Notation hmu b t := (measure_restrict_is_measure hm (B b t)).
Local Notation mu b t := (measure_restrict Leb (B b t)).
Local Notation I b t f a := (is_measure_integral (mu b t) (real_total_integrand f) a%:E).
Local Notation MF b t F := (is_measure_measurable_function (mu b t) (partial_function_total (F : E -> T))).

Theorem giusti_10_28_interior_harmonic_gradient_decay :
  exists K : R, 0 <= K /\ forall (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (b : E) rho t a,
    0 < t -> t <= rho -> B b rho `<=` [set x : E | U x] ->
    I b rho (fun x => (NH (D f x))^+2) a ->
    exists d, MF b t (D f) /\ I b t (fun x => (NH (D f x))^+2) d /\
      0 <= d <= K*(t/rho)^+m*a.
Proof.
have [K [hK hEstimate]] := @giusti_10_28_interior_harmonic_gradient_decay_uniform R m k A c M hcM hM hStrong.
exists K; split; first exact hK.
exact: (@hEstimate U).
Qed.

End InteriorHarmonicGradientDecay.
