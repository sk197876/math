(** Federer (1969), 5.2.5, pp. 538–539. The estimate
    at the centre follows by substituting the decay
    estimate into the Sobolev inequality on the
    erratum's half-radius ball. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets
  constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness NormRegularity EuclideanBallVolume CoveringFamilyUP MetricClosedBalls
  RealPower RealExponentialUP RealExponentialSealed EllipticJetBallNorm EllipticJetCompactNorm
  EllipticJetSobolev HarmonicCentreFromSobolev.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_centre_coefficient]: the second
    displayed coefficient in Federer 5.2.5, p. 538,
    with the reciprocal radius power written as a negative
    power of half the radius. Here d=q-p and C=sqrt(M/c). *)
Definition elliptic_centre_coefficient (R : realType) m N d (C rho : R) :=
  (2*N%:R)*(Num.sqrt (euclidean_unit_ball_volume R m))^-1 *
    real_power (rho/2) (- (m%:R/2)-d%:R) *
    (C^+(N+d)*(((N+d)%N)%:R)^+(N+d)) * (@RealExponential.exponential R 1).

(** Source for [elliptic_centre_coefficient_positive]: all
    factors of the centre estimate in Federer 5.2.5, p. 538,
    are positive. This retains the case of infinite outer norm. *)
Lemma elliptic_centre_coefficient_positive (R : realType) m N d (C rho : R) :
  (0<N)%N -> 0 < C -> 0 < rho -> 0 < elliptic_centre_coefficient m N d C rho.
Proof.
move=> hN hC hR.
have hV := (euclidean_unit_ball_volumeE R m).2.
have hTwo : (0 < (2 : R)) by rewrite ltr0n.
have hHalf : 0 < rho/2 := divr_gt0 hR hTwo.
have hD : (0 < (N+d)%N)%N := leq_trans hN (leq_addr _ _).
have hNat : (0 < N%:R :> R) by rewrite ltr0n.
have hIndex : (0 < ((N+d)%N)%:R :> R) by rewrite ltr0n.
have hInv : (0 < (Num.sqrt (euclidean_unit_ball_volume R m))^-1).
  by rewrite invr_gt0 sqrtr_gt0.
have hRadius := real_power_strictly_positive (- (m%:R/2)-d%:R) hHalf.
have hPower := mulr_gt0 (exprn_gt0 (N+d)%N hC) (exprn_gt0 (N+d)%N hIndex).
have hExp := real_exponential_positive (RealExponential.laws R) 1.
exact: mulr_gt0 (mulr_gt0 (mulr_gt0 (mulr_gt0 (mulr_gt0 hTwo hNat) hInv) hRadius) hPower) hExp.
Qed.

Section EllipticCentreEstimate.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Variables (U : set X) (f : X -> Y) (b : T).
Local Notation J i r := (@elliptic_jet_ball_l2_norm R m k U f i b r).
Local Notation L i := (@elliptic_jet_ball_length R m k U f i).
Local Notation S i := (Num.sqrt ((i`!)%:R : R)).

(** Source for [elliptic_centre_estimate_from_decay]: Federer
    5.2.5, pp. 538–539, the passage from the first displayed
    inequality to the second. The given decay inequalities
    are used only between the original radius and half of it. *)
Theorem elliptic_centre_estimate_from_decay (N p q : nat) (C rho : R) :
  (m < N.+1+N.+1)%N -> (p <= q)%N -> 1 <= C -> 0 < rho ->
  metric_open_ball b rho `<=` [set x : T | U x] ->
  norm_class_all_orders GX GY U f ->
  (forall i, (i <= N.+1)%N ->
    ((S (q+i)%N)%:E * J (q+i)%N (rho/2) <=
      (((C*((q+i-p)%N)%:R)/(rho/2))^+(q+i-p))%:E * ((S p)%:E * J p rho))%E) ->
  ((S q*L q b)%:E <=
    (elliptic_centre_coefficient m N.+1 (q-p)%N C rho)%:E * ((S p)%:E * J p rho))%E.
Proof.
move=> hN hpq hC hR hBU hf hDecay.
have hC0 := lt_le_trans ltr01 hC.
have hp0 : 0 < S p by rewrite sqrtr_gt0 ltr0n fact_gt0.
have hCoefficient := @elliptic_centre_coefficient_positive R m N.+1 (q-p)%N C rho
  (ltn0Sn N) hC0 hR.
have [hP0 _] := @elliptic_jet_ball_subset_square_integral R m k U f hf p b rho hBU.
case hOut : (J p rho)=> [a| |].
2: by rewrite ?hOut (gt0_muley (lte_tofin hp0)) (gt0_muley (lte_tofin hCoefficient)) leey.
2: by move: hP0; rewrite hOut leeNy_eq.
have ha : 0 <= a by move: hP0; rewrite hOut lee_fin.
pose r := rho/2.
have hr : 0 < r by rewrite /r divr_gt0 // ltr0n.
have hrR : r < rho by rewrite /r; lra.
have hClosed : metric_closed_ball b r `<=` [set x : T | U x].
  move=> x hx; apply: hBU.
  exact: le_lt_trans hx hrR.
have hOpen : metric_open_ball b r `<=` [set x : T | U x].
  move=> x hx; apply: hClosed; exact: ltW hx.
have [u hu] := choice (fun i => @elliptic_jet_ball_finite_inside R m k U f b r (q+i)%N hf hClosed).
have [g [_ [hSob hIdentity]]] := @elliptic_jet_sobolev_finite R m k U f q N b r u
  hr hN hOpen hf (fun i _ => hu i).
pose d := (q-p)%N.
have hNumeral i : (q+i-p = i+d)%N by rewrite /d (addnC q i) addnBA.
have hBound i (hi : (i <= N.+1)%N) :
    S (q+i)%N*u i <= ((C*((i+d)%N)%:R)/r)^+(i+d)*(S p*a).
  have h := hDecay i hi.
  by move: h; rewrite -/r hu hOut -!EFinM lee_fin hNumeral.
have hA : 0 <= S p*a := mulr_ge0 (ltW hp0) ha.
have h := @harmonic_centre_from_sobolev R m N.+1 q d r C (S p*a) (L q b)
  (fun i => S (q+i)%N*u i) g hr hC hA hSob hIdentity hBound.
rewrite -!EFinM lee_fin.
have hReorder : elliptic_centre_coefficient m N.+1 (q-p)%N C rho*(S p*a) =
    ((2*N.+1%:R)*(Num.sqrt (euclidean_unit_ball_volume R m))^-1) *
    real_power r (- (m%:R/2)-d%:R) * (S p*a) *
    (C^+(N.+1+d)*(((N.+1+d)%N)%:R)^+(N.+1+d)) * RealExponential.exponential 1.
  rewrite /elliptic_centre_coefficient -/r -/d; ring.
by rewrite hReorder.
Qed.
End EllipticCentreEstimate.
