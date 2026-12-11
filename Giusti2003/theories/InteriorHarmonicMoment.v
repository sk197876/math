(** Giusti (2003), section 10.2, equations (10.28) and (10.30).
    Integrate the interior pointwise estimate for the actual
    homogeneous derivative. The Euclidean ball volume gives
    the printed dimension exponent. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness Hom CoveringFamilyUP MetricClosedBalls
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms ConstantEllipticHarmonic
  EllipticJetBallNorm EllipticCentreEstimate HarmonicCentreEstimate
  HarmonicHolderCoefficients HarmonicHolderEstimate RealPower.
Import Order.TTheory GRing.Theory Num.Theory.
From Federer Require Import EuclideanLebesgueDimensions EuclideanBallVolume
  RealPowerSuccessor RealPowerContinuity RealPowerNaturalHausdorff
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureSubsetIntegral RestrictedIntegralIdentity SummableRealFunctionUP
  FiniteMeasureBoundedNorm VectorDaniellPairingMeasurability RadialHolderExtensionPolar
  ClassOneWeakHarmonic SobolevHilbertDifferential SobolevHilbertContinuity
  TotalScalarCutoff MeasureIntegralAlmostEquality AdmissibleDeformationRectifiableRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasurableAlmostModification PartialFunctionUP.
From Giusti2003 Require Import InteriorHarmonicLengthBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorUniformHarmonicMoment.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Variables (A : S_m H R^o 2).
Variables (c M : R).
Hypotheses (hcM : c <= M)
  (hM : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E)
  (hStrong : is_strong_ellipticity_bound A c).
Local Notation J U f q := (@elliptic_jet_ball_l2_norm R m k U f q).
Local Notation L U f q := (@elliptic_jet_ball_length R m k U f q).
Local Notation sqrtRatio := (Num.sqrt (M/c)).
Local Notation exponent := (-((m%:R:R)/2)).

Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation B b t := (metric_open_ball b t).
Local Notation hmu b t := (measure_restrict_is_measure hm (B b t)).
Local Notation mu b t := (measure_restrict Leb (B b t)).
Local Notation I b t f a := (is_measure_integral (mu b t) (real_total_integrand f) a%:E).

Theorem giusti_10_30_interior_harmonic_moment_uniform :
  exists C : R, 0 <= C /\ forall (U : set X) (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (b : E) rho t q a,
    0 < t -> t <= rho/2 -> 0 <= a ->
    B b rho `<=` [set x : E | U x] -> (J U f q b rho <= a%:E)%E ->
    exists d, I b t (fun x => (L U f q x)^+2) d /\ 0 <= d <= C*(t/rho)^+m*a^+2.
Proof.
have [K [hK hBound]] := @giusti_10_30_interior_harmonic_length_uniform R m k A c M hcM hM hStrong.
pose V := euclidean_unit_ball_volume R m.
have hV := ltW (euclidean_unit_ball_volumeE R m).2.
exists (K^+2*V*(2:R)^+m); split.
- exact: mulr_ge0 (mulr_ge0 (sqr_ge0 K) hV) (exprn_ge0 _ (ler0n R 2)).
move=> U f hHarm b rho t q a ht htR ha hBall hNorm.
pose s := rho/2.
have hs := lt_le_trans ht htR.
have h2 : (0:R) < 2 by rewrite ltr0n.
have hR : 0 < rho by move: hs; rewrite /s (ltr_pdivlMr _ _ h2) mul0r.
have hsR : s < rho by rewrite /s; lra.
have eGap : rho-s=s by rewrite /s; lra.
pose W := K*real_power s exponent*a.
have hW : 0 <= W := mulr_ge0 (mulr_ge0 hK (real_power_nonnegative s exponent)) ha.
have hSub : B b t `<=` [set x : E | U x].
  move=> x hx; exact: hBall x (lt_trans (lt_le_trans hx htR) hsR).
have hMeas := @elliptic_open_ball_measurable R m b t.
have [_ hSq] := @elliptic_jet_ball_subset_square_integral R m k U f hHarm.1 q b t hSub.
have hSq0 := (@restricted_integral_zero_extension_iff R E Leb hm (B b t) _ _ hMeas).2 hSq.
pose Vt := V*t^+m.
have hMass : mu b t setT = Vt%:E.
  by rewrite /measure_restrict setIT /Vt /V; exact: elliptic_open_ball_measure ht.
have hConst := @finite_measure_constant_integral R E (mu b t) (hmu b t) Vt (W^+2) hMass.
have hConst0 : I b t (fun _ => W^+2) (W^+2*Vt).
  by apply: (measure_integral_graph_equivalent _ hConst)=> x z; rewrite real_total_integrand_graph.
have hPt x (hx : B b t x) : Num.norm ((L U f q x)^+2) <= W^+2.
  have hC : metric_closed_ball b s x := ltW (lt_le_trans hx htR).
  have hB := @hBound U f hHarm b s rho q a hs hsR ha hBall hNorm x hC.
  rewrite eGap in hB.
  have h0 : 0 <= L U f q x by exact: sobolev_hilbert_differential_length_nonnegative.
  by rewrite (ger0_norm (sqr_ge0 _)) (ler_sqr h0 hW).
pose field x := (L U f q x)^+2.
pose cut := total_scalar_cutoff (B b t) field.
have hAgree : measure_almost_everywhere (mu b t)
    (partial_function_agreement (real_total_integrand field) (real_total_integrand cut)).
  apply: (@measure_almost_everywhere_mono R E (mu b t) (hmu b t) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hm (B b t)))=> x hx.
  by exists (field x)%:E; rewrite !real_total_integrand_graph /cut total_scalar_cutoff_on.
have hCutM := @measurable_function_almost_equal R E _ (mu b t) (hmu b t) _ _ hSq0.1 hAgree.
have hPt0 x : Num.norm (cut x) <= W^+2.
  case: (pselect (B b t x))=> hx; first by rewrite /cut total_scalar_cutoff_on //; exact: hPt.
  by rewrite /cut total_scalar_cutoff_off // normr0 sqr_ge0.
have [d [hd0 hD]] := @real_total_dominated_integral R E (mu b t) (hmu b t) _ _ _
  hCutM hConst0 hPt0.
have hd : I b t field d.
  apply: (@measure_integral_almost_equal R E (mu b t) (hmu b t) _ _ _ hd0).
  apply: (@measure_almost_everywhere_mono R E (mu b t) (hmu b t) _ _ _ hAgree)=> x [z [hz hA]].
  by exists z.
exists d; split; first exact hd.
apply/andP; split.
- have h0 := @total_integral_nonnegative R E (mu b t) _ _ (hmu b t)
    (fun x => sqr_ge0 (L U f q x)) hd.
  by rewrite lee_fin in h0.
apply: le_trans (le_trans (ler_norm _) hD) _.
have ePow : (real_power s exponent)^+2 = (s^+m)^-1.
  have eExpo : exponent+exponent = -(m%:R:R) by lra.
  rewrite expr2 -real_power_add_exponents_positive // eExpo real_power_negative_exponent //.
  by rewrite real_power_natural_exponent // ltW.
have e0 : W^+2*Vt = K^+2*V*(t/s)^+m*a^+2.
  rewrite /W /Vt !exprMn ePow -exprVn.
  ring.
rewrite e0 /s.
have e1 : t/(rho/2) = 2*(t/rho).
  by field; rewrite gt_eqF.
rewrite e1 exprMn.
have e2 : K^+2*V*(2^+m*(t/rho)^+m)*a^+2 = (K^+2*V*2^+m)*(t/rho)^+m*a^+2 by ring.
by rewrite e2.
Qed.
End InteriorUniformHarmonicMoment.

Section InteriorHarmonicMoment.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Variables (U : set X) (A : S_m H R^o 2).
Variables (c M : R).
Hypotheses (hcM : c <= M)
  (hM : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E)
  (hStrong : is_strong_ellipticity_bound A c).
Local Notation J f q := (@elliptic_jet_ball_l2_norm R m k U f q).
Local Notation L f q := (@elliptic_jet_ball_length R m k U f q).
Local Notation sqrtRatio := (Num.sqrt (M/c)).
Local Notation exponent := (-((m%:R:R)/2)).

Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation B b t := (metric_open_ball b t).
Local Notation hmu b t := (measure_restrict_is_measure hm (B b t)).
Local Notation mu b t := (measure_restrict Leb (B b t)).
Local Notation I b t f a := (is_measure_integral (mu b t) (real_total_integrand f) a%:E).

Theorem giusti_10_30_interior_harmonic_moment :
  exists C : R, 0 <= C /\ forall (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (b : E) rho t q a,
    0 < t -> t <= rho/2 -> 0 <= a ->
    B b rho `<=` [set x : E | U x] -> (J f q b rho <= a%:E)%E ->
    exists d, I b t (fun x => (L f q x)^+2) d /\ 0 <= d <= C*(t/rho)^+m*a^+2.
Proof.
have [K [hK hEstimate]] := @giusti_10_30_interior_harmonic_moment_uniform R m k A c M hcM hM hStrong.
exists K; split; first exact hK.
exact: (@hEstimate U).
Qed.

End InteriorHarmonicMoment.
