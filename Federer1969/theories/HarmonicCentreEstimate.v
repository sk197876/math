(** Federer (1969), 5.2.5, pp. 538–539. Use the first
    derivative estimate on the half-radius ball and then
    apply the Taylor estimate of 5.2.4. *)
From mathcomp Require Import all_boot all_order all_algebra reals classical_sets constructive_ereal lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric HilbertFormCompactness CoveringFamilyUP SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms ConstantEllipticHarmonic EllipticJetBallNorm
  HarmonicDerivativeNormBound EllipticCentreEstimate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_sqrt_ratio_ge_one]: the ratio of
    the norm bound to the ellipticity bound in Federer
    5.2.5, pp. 538–539. *)
Lemma elliptic_sqrt_ratio_ge_one (R : realType) (c M : R) :
  0 < c -> c <= M -> 1 <= Num.sqrt (M/c).
Proof.
move=> hc hcM.
have h : 1 <= M/c by rewrite ler_pdivlMr // mul1r.
have hM0 := le_trans ler01 h.
rewrite -(ler_sqr (ler01 : (0 <= 1 :> R)) (sqrtr_ge0 _)).
by rewrite expr1n (sqr_sqrtr hM0).
Qed.

Section HarmonicCentre.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Variables (U : set X) (A : S_m H R^o 2) (f : X -> Y).
Variables (c M : R) (b : T).
Local Notation J i r := (@elliptic_jet_ball_l2_norm R m k U f i b r).
Local Notation L i := (@elliptic_jet_ball_length R m k U f i).

(** Source for [harmonic_derivative_centre_bound]: the
    second displayed inequality of Federer 5.2.5,
    p. 538, with the radius corrected as in the erratum.
    The constant is exactly that of the printed estimate. *)
Theorem harmonic_derivative_centre_bound (N p q : nat) (rho : R) :
  (m < N.+1+N.+1)%N -> (p <= q)%N -> 0 < rho ->
  c <= M ->
  (symmetric_operator_norm GH.1 (fun a : R^o => (`|a|)%R) A <= M%:E)%E ->
  is_strong_ellipticity_bound A c -> is_constant_elliptic_harmonic U A f ->
  metric_open_ball b rho `<=` [set x : T | U x] ->
  ((Num.sqrt (q`!%:R) * L q b)%:E <=
    (elliptic_centre_coefficient m N.+1 (q-p)%N (Num.sqrt (M/c)) rho)%:E *
    ((Num.sqrt (p`!%:R))%:E * J p rho))%E.
Proof.
move=> hN hpq hR hcM hM hStrong hf hBU.
have hC := elliptic_sqrt_ratio_ge_one hStrong.1 hcM.
apply: (@elliptic_centre_estimate_from_decay R m k U f b N p q _ rho
  hN hpq hC hR hBU hf.1).
move=> i _.
have hpqi : (p <= q+i)%N := leq_trans hpq (leq_addr i q).
have hr : 0 < rho/2 by rewrite divr_gt0 // ltr0n.
have hrR : rho/2 < rho by lra.
have hGap : rho-rho/2 = rho/2 by lra.
have h := @harmonic_derivative_norm_bound R m k U A f c M b p (q+i)%N (rho/2) rho
  hcM hM hStrong hf hpqi hr hrR hBU.
by rewrite hGap in h.
Qed.
End HarmonicCentre.
