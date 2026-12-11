(** Giusti (2003), section 10.2, equations (10.28)–(10.31),
    pp. 357–358. The Lipschitz estimate for each homogeneous
    directional derivative yields the extra oscillation power.
    Use the centre estimate of Federer 5.2.5 with a translated
    ball about each evaluation point. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness Hom CoveringFamilyUP MetricClosedBalls
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms ConstantEllipticHarmonic
  EllipticJetBallNorm EllipticCentreEstimate HarmonicCentreEstimate
  HarmonicHolderCoefficients HarmonicHolderEstimate RealPower RealPowerDivision
  RealPowerSuccessor RealPowerContinuity HarmonicDerivativeAnalytic EllipticGradientJetNorm
  EllipticL2 CurrentMapDifferential PartialFunctionBasic NormDifferentialUP NormClassOneUP
  NormDifferentialConvexBound InnerMetric NormConvexHullDiameter
  EuclideanHomCompositionBound HomSpaceTopology InnerConvex FiniteCoordinates.
From Giusti2003 Require Import InteriorHarmonicSuccessorBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorUniformHarmonicValueLipschitz.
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

Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation Df U f := (@current_map_differential R m k U f).

Theorem giusti_10_31_interior_harmonic_value_lipschitz_uniform :
  exists C : R, 0 <= C /\ forall (U : set X) (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (b : E) r rho a,
    0 < r -> r < rho -> 0 <= a ->
    metric_open_ball b rho `<=` [set x : E | U x] ->
    (elliptic_ball_l2_norm b rho
      (partial_function_total (fun x : E => (f x : inner_metric_space hY))) <= a%:E)%E ->
    forall x y, metric_closed_ball b r x -> metric_closed_ball b r y ->
      NY (f x-f y) <= C*real_power (rho-r) (exponent-1)*a*NX (x-y).
Proof.
have [K [hK hSlope]] := @giusti_10_31_interior_harmonic_successor_length_uniform R m k A c M hcM hM hStrong.
exists (2*K); split; first exact: mulr_ge0 (ler0n R 2) hK.
move=> U f hHarm b r rho a hr hrR ha hBall hNorm.
pose s := rho-r.
have hs : 0 < s by rewrite /s subr_gt0.
have hJ : (J U f 0%N b rho <= a%:E)%E.
  by rewrite (@elliptic_degree_zero_jet_ball_norm R m k U f b rho hHarm.1 hBall).
have hCap z (hz : metric_closed_ball b r z) :
    inner_norm hH (Df U f z) <= 2*K*real_power s (exponent-1)*a.
  have hU0 := hBall z (le_lt_trans hz hrR).
  have h := @hSlope U f hHarm b r rho 0%N a hr hrR ha hBall hJ z hz.
  rewrite sqrtr1 mul1r (@elliptic_first_jet_length_gradient R m k U f hHarm.1 z hU0) -/s in h.
  have e0 : real_power s (exponent-1)=real_power s exponent/s.
    rewrite (@real_power_add_exponents_positive R s exponent (-1) hs).
    by rewrite (@real_power_negative_exponent R s 1 hs) real_power_one_exponent ?ltW.
  have e1 : 2/s*(K*real_power s exponent)*a = 2*K*(real_power s exponent/s)*a by ring.
  by move: h; rewrite e1 -e0.
have hClosed : metric_closed_ball b r = [set z : E | NX (z-b) <= r].
  apply/seteqP; split=> z; by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
have hConvex : is_inner_convex (metric_closed_ball b r).
  rewrite hClosed; exact: (@norm_ball_inner_convex R X NX GX b r).
pose B := 2*K*real_power s (exponent-1)*a.
have hB : 0 <= B := mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 2) hK)
  (real_power_nonnegative s (exponent-1))) ha.
apply: (@norm_differential_convex_bound R X Y NX NY GX GY U (metric_closed_ball b r) f B hConvex hB).
move=> z hz.
have hU0 := hBall z (le_lt_trans hz hrR).
have hDz := @current_map_differential_actual R m k U f hHarm.1 z hU0.
exists (Df U f z); split; first exact hDz.
move=> v.
have h0 := @hom_operator_norm_bound R X Y _ _ hX hY m
  (@coordinate_basis R m) (@coordinate_basisP R m) (Df U f z) v.
have h1 := le_trans (@euclidean_operator_le_hilbert_norm R m k (Df U f z)) (hCap z hz).
exact: le_trans h0 (@ler_wpM2r R (NX v) (inner_norm_nonnegative hX v) _ _ h1).
Qed.
End InteriorUniformHarmonicValueLipschitz.

Section InteriorHarmonicValueLipschitz.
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

Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation Df f := (@current_map_differential R m k U f).

Theorem giusti_10_31_interior_harmonic_value_lipschitz :
  exists C : R, 0 <= C /\ forall (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (b : E) r rho a,
    0 < r -> r < rho -> 0 <= a ->
    metric_open_ball b rho `<=` [set x : E | U x] ->
    (elliptic_ball_l2_norm b rho
      (partial_function_total (fun x : E => (f x : inner_metric_space hY))) <= a%:E)%E ->
    forall x y, metric_closed_ball b r x -> metric_closed_ball b r y ->
      NY (f x-f y) <= C*real_power (rho-r) (exponent-1)*a*NX (x-y).
Proof.
have [K [hK hEstimate]] := @giusti_10_31_interior_harmonic_value_lipschitz_uniform R m k A c M hcM hM hStrong.
exists K; split; first exact hK.
exact: (@hEstimate U).
Qed.

End InteriorHarmonicValueLipschitz.
