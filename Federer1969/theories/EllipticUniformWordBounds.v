(** Federer (1969), 5.2.6, p. 541. The estimates of
    5.2.5 give common bounds for every positive-order
    coordinate partial on each strictly smaller ball. *)
From mathcomp Require Import all_boot all_order all_algebra reals classical_sets constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanCoordinateMetric
  InnerNorm InnerMetric HilbertFormCompactness NormRegularity
  CoveringFamilyUP MetricClosedBalls SymmetricForms SymmetricOperatorNorm
  CurrentMapDifferential EllipticSystemForms ConstantEllipticHarmonic
  EllipticJetBallNorm EllipticCentreEstimate HarmonicCentreEstimate HarmonicHolderEstimate
  EllipticCoordinateWordsAsJets.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticUniformWordBounds.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation e := (@coordinate_basis R m).
Variables (U : set X) (A : S_m H R^o 2).
Variables (f : nat -> seq 'I_m -> X -> Y).
Variables c M gamma : R.
Local Notation D g := (@current_map_differential R m k U g).
Local Notation J n i b r := (@elliptic_jet_ball_l2_norm R m k U (f n [::]) i b r).
Local Notation L n i := (@elliptic_jet_ball_length R m k U (f n [::]) i).

(** Source for [elliptic_uniform_positive_word_bounds]:
    the bounded sets of higher derivative norms in the
    last paragraph of Federer 5.2.6, p. 541. The common
    gradient norm bound controls every positive order,
    uniformly on a fixed smaller closed ball. *)
Theorem elliptic_uniform_positive_word_bounds (b : T) (r rho : R) :
  0 < r -> r < rho -> metric_open_ball b rho `<=` [set x : T | U x] ->
  c <= M -> 0 <= gamma ->
  (symmetric_operator_norm GH.1 (fun a : R^o => (`|a|)%R) A <= M%:E)%E ->
  is_strong_ellipticity_bound A c ->
  (forall n, is_constant_elliptic_harmonic U A (f n [::])) ->
  (forall n s, norm_class_all_orders GX GY U (f n s)) ->
  (forall n s x, U x -> forall i, D (f n s) x (e i) = f n (i::s) x) ->
  (forall n, (J n 1%N b rho <= gamma%:E)%E) ->
  exists B : nat -> R, (forall q, 0 <= B q) /\
    forall n s x, (0 < size s)%N -> metric_closed_ball b r x ->
      NY (f n s x) <= B (size s).
Proof.
move=> hr hrR hBU hcM hgamma hM hStrong hHarm hF hD hGrad.
pose C := Num.sqrt (M/c).
pose gap := rho-r.
pose K q := elliptic_centre_coefficient m m.+1 (q-1)%N C gap.
have hs : 0 < gap by rewrite /gap subr_gt0.
have hC := elliptic_sqrt_ratio_ge_one hStrong.1 hcM.
have hK q : 0 < K q :=
  @elliptic_centre_coefficient_positive R m m.+1 (q-1)%N C gap
     (ltn0Sn m) (lt_le_trans ltr01 hC) hs.
exists (fun q => K q*gamma); split; first by move=> q; exact: mulr_ge0 (ltW (hK q)) hgamma.
move=> n s x hSize hx.
have hSub := @harmonic_inner_ball_inclusion R m b r rho x hx.
have hSmall y (hy : metric_open_ball x gap y) : U y := hBU y (hSub y hy).
have hN : (m < m.+1+m.+1)%N := leq_trans (leqnn m.+1) (leq_addr _ _).
have hCentre := @harmonic_derivative_centre_bound R m k U A (f n [::]) c M x m
  1%N (size s) gap hN hSize hs hcM hM hStrong (hHarm n) hSmall.
have hFactOne : (1`!%:R : R) = 1 by rewrite factS fact0 muln1.
rewrite hFactOne sqrtr1 mul1e in hCentre.
have hJ := @elliptic_jet_ball_l2_norm_inclusion R m k U (f n [::]) (hF n [::])
  1%N x b gap rho hSub hBU.
have hW := lee_wpmul2l (lee_tofin (ltW (hK (size s)))) (le_trans hJ (hGrad n)).
have hWM := le_trans hCentre hW.
have hU := hBU x (le_lt_trans hx hrR).
apply: le_trans (@elliptic_compatible_coordinate_bound R m k U (f n) (hF n) (hD n) s x hU) _.
by move: hWM; rewrite -EFinM lee_fin.
Qed.
End EllipticUniformWordBounds.
