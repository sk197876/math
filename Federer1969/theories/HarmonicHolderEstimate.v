(** Federer (1969), 5.2.5, pp. 538–540. Shift the
    centre to each point of the smaller closed ball.
    The two pointwise bounds give the original Hölder
    constant by splitting at the gap between the radii. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals constructive_ereal
  topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm InnerProductUP HilbertFormCompactness CoveringFamilyUP MetricClosedBalls
  SymmetricForms SymmetricOperatorNorm ContinuousMultilinearSealed HolderConstant
  RealPower RealPowerSuccessor RealPowerContinuity RealExponentialUP RealExponentialSealed
  EuclideanBallVolume EllipticSystemForms ConstantEllipticHarmonic
  EllipticJetFields EllipticJetBallNorm EllipticJetDirectionalBound
  InnerConvex NormConvexHullDiameter NormDifferentialConvexBound
  EllipticCentreEstimate HarmonicCentreEstimate
  HarmonicHolderCoefficients HarmonicHolderInterpolation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HarmonicHolderEstimate.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Variables (U : set X) (A : S_m H R^o 2) (f : X -> Y).
Variables (c M : R) (b : T).
Local Notation J i x s := (@elliptic_jet_ball_l2_norm R m k U f i x s).
Local Notation L i := (@elliptic_jet_ball_length R m k U f i).
Local Notation F i := (@elliptic_jet R m k U f i).
Local Notation Z i := (@ContinuousMultilinear.space R i X Y (inner_norm hX) (inner_norm hY) GX GY).

(** Source for [harmonic_inner_ball_inclusion]: shifting the
    centre to a point of the smaller closed ball, Federer
    5.2.5, p. 539. The original radius becomes rho-r. *)
Lemma harmonic_inner_ball_inclusion r rho (x : T) :
  metric_closed_ball b r x -> metric_open_ball x (rho-r) `<=` metric_open_ball b rho.
Proof.
move=> hx y hy.
have h := le_lt_trans (metric_triangle b x y) (ler_ltD hx hy).
by rewrite addrC subrK in h.
Qed.

(** Source for [harmonic_derivative_holder_bound]: the
    third inequality in Federer 5.2.5, p. 538. The map
    is D^p f on the closed ball, with the Hilbert
    length of 1.10.6 and the exact printed coefficient.
    The estimate includes infinite outer square norms. *)
Theorem harmonic_derivative_holder_bound (N p : nat) (r rho delta : R) :
  (m < N.+1+N.+1)%N ->
  (0 < r) -> (r < rho) -> 0 < delta -> delta <= 1 -> c <= M ->
  (symmetric_operator_norm GH.1 (fun a : R^o => (`|a|)%R) A <= M%:E)%E ->
  is_strong_ellipticity_bound A c -> is_constant_elliptic_harmonic U A f ->
  metric_open_ball b rho `<=` [set x : T | U x] ->
  exists (B : Z p -> Z p -> R) (hB : is_inner_product B),
    (forall x, inner_norm hB (F p x) = L p x) /\
    (@holder_constant R T (inner_metric_space hB) (metric_closed_ball b r) (F p) delta <=
      ((2 * harmonic_holder_prefactor m N.+1 (Num.sqrt (M/c)) *
        real_power (rho-r) (- (m%:R/2)-delta))%:E * J p b rho))%E.
Proof.
move=> hN hr hrR hd hd1 hcM hM hStrong hf hBU.
have [B [hB [D [hL [hDiff hDer]]]]] := @elliptic_jet_directional_bound R m k U f p hf.1.
exists B,hB; split=> //.
pose s := rho-r.
pose C := Num.sqrt (M/c).
pose K := harmonic_holder_prefactor m N.+1 C.
pose W := K * real_power s (- (m%:R/2)).
pose S i := Num.sqrt ((i`!)%:R : R).
have hs : 0 < s by rewrite /s subr_gt0.
have hC : 1 <= C := elliptic_sqrt_ratio_ge_one hStrong.1 hcM.
have hK : 0 <= K := @harmonic_holder_prefactor_nonnegative R m N.+1 C (le_trans ler01 hC).
have hW : 0 <= W := mulr_ge0 hK (@real_power_nonnegative R s (- (m%:R/2))).
have hFact i : 0 < S i by rewrite /S sqrtr_gt0 ltr0n fact_gt0.
have hR : 0 < rho := lt_trans hr hrR.
have hBclosed : metric_closed_ball b r `<=` [set x : T | U x].
  move=> x hx; exact: hBU x (le_lt_trans hx hrR).
have [h0 _] := @elliptic_jet_ball_subset_square_integral R m k U f hf.1 p b rho hBU.
case hOut : (J p b rho)=> [a| |].
2: {
  have hCpos : 0 < C := lt_le_trans ltr01 hC.
  have hV : 0 < euclidean_unit_ball_volume R m := (euclidean_unit_ball_volumeE R m).2.
  have hTwo : (0 < (2 : R)) by rewrite ltr0n.
  have hE := real_exponential_positive (RealExponential.laws R) 1.
  have hNpos : (0 < N.+2%:R :> R) by rewrite ltr0n.
  have hInv : (0 < (Num.sqrt (euclidean_unit_ball_volume R m))^-1).
    by rewrite invr_gt0 sqrtr_gt0.
  have hPow := real_power_strictly_positive (m%:R/2) hTwo.
  have hKpos : 0 < K.
    have hScalar := mulr_gt0 (mulr_gt0 (mulr_gt0 hTwo (exprn_gt0 N.+3 hNpos)) hE) hInv.
    exact: mulr_gt0 (mulr_gt0 hScalar (exprn_gt0 N.+2 hCpos)) hPow.
  have hWeight := mulr_gt0 (mulr_gt0 hTwo hKpos)
    (real_power_strictly_positive (- (m%:R/2)-delta) hs).
  by rewrite -/K -/s ?hOut (gt0_muley (lte_tofin hWeight)) leey.
}
2: by move: h0; rewrite hOut leeNy_eq.
have hA0 : 0 <= a by move: h0; rewrite hOut lee_fin.
have hPoint q (hpq : (p <= q)%N) (x : T) (hx : metric_closed_ball b r x) :
  S q*L q x <= elliptic_centre_coefficient m N.+1 (q-p)%N C s*(S p*a).
  have hSub := @harmonic_inner_ball_inclusion r rho x hx.
  have hSmall y (hy : metric_open_ball x s y) : U y := hBU y (hSub y hy).
  have hBound := @harmonic_derivative_centre_bound R m k U A f c M x N p q s
    hN hpq hs hcM hM hStrong hf hSmall.
  have hJ := @elliptic_jet_ball_l2_norm_inclusion R m k U f hf.1 p x b s rho hSub hBU.
  have hCoeff := @elliptic_centre_coefficient_positive R m N.+1 (q-p)%N C s
    (ltn0Sn N) (lt_le_trans ltr01 hC) hs.
  have hScale := lee_wpmul2l (lee_tofin (ltW (hFact p))) hJ.
  have h := le_trans hBound (lee_wpmul2l (lee_tofin (ltW hCoeff)) hScale).
  by move: h; rewrite hOut -!EFinM lee_fin.
have [hW0 hW1] := @harmonic_holder_centre_coefficients R m N.+1 C s hC hs.
have hP x (hx : metric_closed_ball b r x) : L p x <= W*a.
  have h := hPoint p (leqnn p) x hx.
  rewrite subnn in h.
  have hh := le_trans h (ler_wpM2r (mulr_ge0 (ltW (hFact p)) hA0) hW0).
  have hRight : W*(S p*a) = S p*(W*a) by ring.
  by move: hh; rewrite hRight (ler_pM2l (hFact p)).
have hD x (hx : metric_closed_ball b r x) : Num.sqrt (p.+1%:R : R)*L p.+1 x <= ((2/s)*W)*a.
  have h := hPoint p.+1 (leqnSn p) x hx.
  rewrite subSnn in h.
  have hh := le_trans h (ler_wpM2r (mulr_ge0 (ltW (hFact p)) hA0) hW1).
  have hS : S p.+1 = S p*Num.sqrt (p.+1%:R : R).
    by rewrite /S factS natrM (@sqrtrM R _ _ (ler0n R p.+1)) mulrC.
  have hLeft : S p.+1*L p.+1 x = S p*(Num.sqrt (p.+1%:R : R)*L p.+1 x).
    rewrite hS; ring.
  have hRight : ((2/s)*W)*(S p*a) = S p*(((2/s)*W)*a) by ring.
  by move: hh; rewrite hLeft hRight (ler_pM2l (hFact p)).
pose E := 2*W*a.
have hE : 0 <= E := mulr_ge0 (mulr_ge0 (ler0n R 2) hW) hA0.
have hS0 : 0 <= E/s := divr_ge0 hE (ltW hs).
have hClosedNorm : metric_closed_ball b r = [set x : T | inner_norm hX (x-b) <= r].
  apply/seteqP; split=> x; by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
have hConvex : is_inner_convex (metric_closed_ball b r).
  rewrite hClosedNorm; exact: (@norm_ball_inner_convex R X (inner_norm hX) GX b r).
have hSlope x y : metric_closed_ball b r x -> metric_closed_ball b r y ->
    mdist (F p x : inner_metric_space hB) (F p y) <= (E/s)*mdist x y.
  move=> hx hy; rewrite !inner_metric_distanceE.
  apply: (@norm_differential_convex_bound R X (Z p) (inner_norm hX) (inner_norm hB)
    GX (inner_norm_real_norm hB) U (metric_closed_ball b r) (F p) (E/s)
    hConvex hS0 _ x y hx hy).
  move=> z hz; exists (D z); split; first exact: (hDiff z (hBclosed z hz)).
  move=> v.
  apply: le_trans (hDer z (hBclosed z hz) v) _.
  have hEq : ((2/s)*W)*a = E/s by rewrite /E; ring.
  have hScaled := ler_wpM2r (inner_norm_nonnegative hX v) (hD z hz).
  by rewrite hEq in hScaled.
have hDiam x y (hx : metric_closed_ball b r x) (hy : metric_closed_ball b r y) :
    mdist (F p x : inner_metric_space hB) (F p y) <= E.
  have h := metric_triangle (F p x : inner_metric_space hB) (0 : inner_metric_space hB)
    (F p y : inner_metric_space hB).
  rewrite !inner_metric_distanceE subr0 sub0r inner_normN !hL in h.
  apply: le_trans h _.
  have hSum := lerD (hP x hx) (hP y hy).
  have hEq : W*a+W*a=E by rewrite /E; ring.
  by rewrite hEq in hSum.
have hHolder := @harmonic_holder_from_diameter_and_slope R T (inner_metric_space hB)
  (metric_closed_ball b r) (F p) E s delta hE hs hd hd1 hDiam hSlope.
have hCoefficient : E/real_power s delta = (2*K*real_power s (- (m%:R/2)-delta))*a.
  rewrite /E /W (@real_power_add_exponents_positive R s (- (m%:R/2)) (-delta) hs).
  rewrite (@real_power_negative_exponent R s delta hs); ring.
rewrite -EFinM -hCoefficient.
exact: holder_constant_least_finite hHolder.
Qed.
End HarmonicHolderEstimate.
