(** Giusti (2003), section 10.2, equations (10.28)–(10.31),
    pp. 357–358. For oscillation on an interior ball, control
    one more derivative of the homogeneous comparison.
    Use the centre estimate of Federer 5.2.5 with a translated
    ball about each evaluation point. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness Hom CoveringFamilyUP MetricClosedBalls
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms ConstantEllipticHarmonic
  EllipticJetBallNorm EllipticCentreEstimate HarmonicCentreEstimate
  HarmonicHolderCoefficients HarmonicHolderEstimate RealPower.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorUniformHarmonicSuccessorBound.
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

Theorem giusti_10_31_interior_harmonic_successor_length_uniform :
  exists C : R, 0 <= C /\ forall (U : set X) (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (b : E) r rho q a,
    0 < r -> r < rho -> 0 <= a ->
    metric_open_ball b rho `<=` [set x : E | U x] ->
    (J U f q b rho <= a%:E)%E ->
    forall x, metric_closed_ball b r x ->
      Num.sqrt (q.+1%:R:R)*L U f q.+1 x <= ((2/(rho-r))*(C*real_power (rho-r) exponent))*a.
Proof.
pose N := m.
pose C := harmonic_holder_prefactor m N.+1 sqrtRatio.
have hRatio := @elliptic_sqrt_ratio_ge_one R c M hStrong.1 hcM.
have hC := @harmonic_holder_prefactor_nonnegative R m N.+1 sqrtRatio (le_trans ler01 hRatio).
exists C; split; first exact hC.
move=> U f hHarm b r rho q a hr hrr ha hBall hNorm x hx.
pose s := rho-r.
have hs : 0 < s by rewrite /s subr_gt0.
have hN : (m < N.+1+N.+1)%N.
  exact: leq_addr m.+1 m.+1.
have hSub := @harmonic_inner_ball_inclusion R m b r rho x hx.
have hSmall : metric_open_ball x s `<=` [set y : E | U y].
  by move=> y hy; exact: hBall y (hSub y hy).
have hN0 := @elliptic_jet_ball_l2_norm_inclusion R m k U f hHarm.1 q x b s rho hSub hBall.
have hA0 := le_trans hN0 hNorm.
have hNq : (q <= q.+1)%N := leqnSn q.
have hPoint := @harmonic_derivative_centre_bound R m k U A f c M x N q q.+1 s
  hN hNq hs hcM hM hStrong hHarm hSmall.
rewrite subSnn in hPoint.
pose S i := Num.sqrt (i`!%:R : R).
have hS i : 0 < S i by rewrite /S sqrtr_gt0 ltr0n fact_gt0.
have hK := @elliptic_centre_coefficient_positive R m N.+1 1%N sqrtRatio s
  (ltn0Sn N) (lt_le_trans ltr01 hRatio) hs.
have hB := le_trans hPoint (lee_wpmul2l (lee_tofin (ltW hK))
  (lee_wpmul2l (lee_tofin (ltW (hS q))) hA0)).
rewrite -/S -!EFinM lee_fin in hB.
have [_ hW] := @harmonic_holder_centre_coefficients R m N.+1 sqrtRatio s hRatio hs.
have h0 := le_trans hB (@ler_wpM2r R (S q*a) (mulr_ge0 (ltW (hS q)) ha) _ _ hW).
have eS : S q.+1 = S q*Num.sqrt (q.+1%:R:R).
  by rewrite /S factS natrM (@sqrtrM R _ _ (ler0n R q.+1)) mulrC.
have eLeft : S q.+1*L U f q.+1 x = S q*(Num.sqrt (q.+1%:R:R)*L U f q.+1 x)
  by rewrite eS mulrA.
have eRight : (2/s*(C*real_power s exponent))*(S q*a) =
    S q*((2/s*(C*real_power s exponent))*a) by ring.
by move: h0; rewrite -/C eLeft eRight (ler_pM2l (hS q)).
Qed.
End InteriorUniformHarmonicSuccessorBound.

Section InteriorHarmonicSuccessorBound.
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

Theorem giusti_10_31_interior_harmonic_successor_length :
  exists C : R, 0 <= C /\ forall (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (b : E) r rho q a,
    0 < r -> r < rho -> 0 <= a ->
    metric_open_ball b rho `<=` [set x : E | U x] ->
    (J f q b rho <= a%:E)%E ->
    forall x, metric_closed_ball b r x ->
      Num.sqrt (q.+1%:R:R)*L f q.+1 x <= ((2/(rho-r))*(C*real_power (rho-r) exponent))*a.
Proof.
have [K [hK hEstimate]] := @giusti_10_31_interior_harmonic_successor_length_uniform R m k A c M hcM hM hStrong.
exists K; split; first exact hK.
exact: (@hEstimate U).
Qed.

End InteriorHarmonicSuccessorBound.
