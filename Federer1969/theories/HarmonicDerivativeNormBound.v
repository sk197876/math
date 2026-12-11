(** Federer (1969), 5.2.5, p. 538, first displayed
    estimate, proved using the equally spaced radii
    on p. 539. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerMetric HilbertFormCompactness CoveringFamilyUP MetricClosedBalls
  SymmetricForms SymmetricOperatorNorm ConstantEllipticHarmonic EllipticSystemForms
  EllipticHarmonicDirectional EllipticCoordinateWordHarmonic EllipticJetBallNorm
  EllipticJetEnergyStep EllipticEnergyIteration.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HarmonicDerivativeNormBound.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Variables (U : set X) (A : S_m H R^o 2) (f : X -> Y).
Variables (c M : R) (b : T).
Local Notation N i := (@elliptic_jet_ball_l2_norm R m k U f i).
Local Notation L := (@elliptic_weighted_jet_ball_norm R m k U f b).

(** Source for [harmonic_derivative_norm_bound]: Federer
    5.2.5, p. 538, first display. The factor is exactly
    [sqrt(M/c) (q-p)/(rho-r)] raised to the power (q-p).
    The local norms range over the original balls, both
    when p=q and when the outer norm is infinite. *)
Theorem harmonic_derivative_norm_bound (p q : nat) (r rho : R) :
  (c <= M)%R ->
  (symmetric_operator_norm GH.1 (fun a : R^o => (`|a|)%R) A <= M%:E)%E ->
  is_strong_ellipticity_bound A c -> is_constant_elliptic_harmonic U A f ->
  (p <= q)%N -> (0 < r)%R -> (r < rho)%R ->
  metric_open_ball b rho `<=` [set x : T | U x] ->
  ((Num.sqrt (q`!%:R : R))%:E * N q b r <=
    (((Num.sqrt (M/c) * (q-p)%N%:R / (rho-r))^+(q-p))%:E *
      ((Num.sqrt (p`!%:R : R))%:E * N p b rho)))%E.
Proof.
move=> hcM hM hStrong hf hpq hr hGap hBall.
have hSub (s : R) (hs : (s <= rho)%R) : metric_open_ball b s `<=` [set x : T | U x].
  move=> x hx; exact: hBall x (lt_le_trans hx hs).
have hMono i u v : (0 < u)%R -> (u <= v)%R -> (v <= rho)%R -> (L i u <= L i v)%E.
  move=> _ huv hv; rewrite /elliptic_weighted_jet_ball_norm.
  apply: lee_wpmul2l; first by rewrite lee_fin sqrtr_ge0.
  exact: (@elliptic_jet_ball_l2_norm_mono R m k U f hf.1 i b u v huv (hSub v hv)).
have hWords i : forall s : {ffun 'I_i -> 'I_m},
    is_constant_elliptic_harmonic U A (@elliptic_coordinate_word R m k U f i s).
  apply: (@elliptic_coordinate_word_harmonic R m k U A f _ hf i).
  move=> g v hg; exact: (@elliptic_harmonic_directional R m k U A v g hg).
have hStep i u v : (0 < u)%R -> (u < v)%R -> (v <= rho)%R ->
    (L i.+1 u <= (Num.sqrt (M/c)/(v-u))%:E * L i v)%E.
  move=> hu huv hv.
  exact: (@elliptic_jet_ball_energy_step R m k U A f c M b i u v
    hcM hM hStrong hf (hWords i) hu huv (hSub v hv)).
exact: (@elliptic_iterate_local_energy_bound R (Num.sqrt (M/c)) L p q r rho
  (sqrtr_ge0 _) hr hGap hpq hMono hStep).
Qed.
End HarmonicDerivativeNormBound.
