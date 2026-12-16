(** OpenAI (2026), Proposition 4.3. The Gaussian factor
    in the partition on the ball of a contact. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import CoveringFamilyUP MetricClosedBalls.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  RealPower CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP.
From Federer Require Import RealPowerContinuity RealPowerHalfNatural.
From OpenAI2026aer Require Import GaussianRadius GaussianKernel
  InwardSignedWeight InwardProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationCell.
Variables (R : realType) (X : metricType R).
Variables (m : nat) (x z : X) (s t l : R).
Local Notation q y := (mdist x y / s).
Local Notation G := (@aer_gaussian R X x s m).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation J := (E 1*G z).
Local Notation cell y := (mdist z y < l).

Hypotheses (sp : 0 < s) (lp : 0 < l) (tn : 0 <= t)
  (small : l*(1+t) <= s) (centre : mdist x z <= t*s).

(** Source for [aer_cell_radius]: blueprint eq:ct:gaussian-cells.
    The common radius is bounded above by the radius at each
    centre in the truncated Gaussian ball. *)
Lemma aer_cell_radius :
  l <= aer_gaussian_radius x s z /\ l <= s.
Proof.
have pos : 0 < 1+t by move: tn; lra.
have lo := @aer_gaussian_radius_lower R X x s sp t z centre.
have le : l <= aer_gaussian_radius x s z.
  by apply: le_trans _ lo; rewrite ler_pdivlMr.
exact (conj le (le_trans le (andP (aer_gaussian_radius_range x sp z)).2)).
Qed.

(** Source for [aer_cell_value]: blueprint eq:ct:cell-sum. *)
Lemma aer_cell_value y : cell y -> 0 <= G y <= J.
Proof.
move=> near.
have [le _] := aer_cell_radius.
have high := (@aer_gaussian_comparison R X x s m sp z y (le_trans (ltW near) le)).2.
by rewrite (ltW (aer_gaussian_positive x m sp y)) high.
Qed.

(** Source for [aer_cell_distance]: blueprint eq:ct:gaussian-cells.
    The normalised distance is at most 1+t throughout a cell. *)
Lemma aer_cell_distance y : cell y -> q y <= 1+t.
Proof.
move=> near.
rewrite ler_pdivrMr // mulrDl mul1r.
apply: (le_trans (metric_triangle x z y)).
have le := le_trans (ltW near) aer_cell_radius.2.
by move: centre; lra.
Qed.

(** Source for [aer_cell_square]: blueprint eq:ct:gaussian-cells.
    The square of the normalised distance is Lipschitz on the
    cell with constant 2/l. *)
Lemma aer_cell_square y u :
  cell y -> cell u -> `|(q u)^+2-(q y)^+2|* l <= 2*mdist y u.
Proof.
move=> near close.
have yn := divr_ge0 (mdist_ge0 x y) (ltW sp).
have un := divr_ge0 (mdist_ge0 x u) (ltW sp).
have dn := mdist_ge0 y u.
have diff := @aer_gaussian_distance_change R X x s sp u y.
rewrite (metric_sym u y) in diff.
have le : q u+q y <= 2*(1+t).
  by have := aer_cell_distance near; have := aer_cell_distance close; lra.
rewrite subr_sqr normrM (ger0_norm (addr_ge0 un yn)).
apply: (le_trans (ler_wpM2r (ltW lp) (ler_pM (normr_ge0 _) (addr_ge0 un yn) diff le))).
have eqn : mdist y u/s * (2*(1+t))* l = (2*mdist y u/s)*(l*(1+t)) by ring.
rewrite eqn.
have pn := divr_ge0 (mulr_ge0 (ler0n R 2) dn) (ltW sp).
by have := ler_wpM2l pn small; rewrite divfK ?gt_eqF.
Qed.

(** Source for [aer_cell_change]: blueprint eq:ct:gaussian-cells.
    Use the tangent inequality for the exponential at the
    endpoint with larger Gaussian value. *)
Lemma aer_cell_change y u :
  cell y -> cell u -> (G y-G u)* l <= J*mdist y u.
Proof.
move=> near close.
pose a := (q y)^+2/2-(q u)^+2/2.
have shift : G y * E a = G u.
  rewrite /G -mulrA -(real_exponential_add laws).
  by congr (_*E _); rewrite /a; ring.
have yn := (andP (aer_cell_value near)).1.
have high := (andP (aer_cell_value near)).2.
have bound := ler_wpM2l yn (real_exponential_tangent laws a).
rewrite shift mulrDr mulr1 in bound.
have inc : G y-G u <= G y * (-a) by rewrite mulrN; lra.
apply: (le_trans (ler_wpM2r (ltW lp) inc)).
have fin : G y * mdist y u <= J * mdist y u := ler_wpM2r (mdist_ge0 y u) high.
apply: (le_trans _ fin); rewrite -[G y * _ * l]mulrA.
apply: (ler_wpM2l yn).
have le := aer_cell_square near close.
have cmp := ler_wpM2r (ltW lp) (ler_norm ((q u)^+2-(q y)^+2)).
by rewrite /a; nra.
Qed.

(** Source for [aer_cell_gaussian]: blueprint eq:ct:gaussian-cells.
    The Gaussian divided by its comparison bound has the
    required local Lipschitz constant. *)
Lemma aer_cell_gaussian y u :
  cell y -> cell u -> `|G y-G u|* l <= J*(1*mdist y u).
Proof.
move=> near close.
rewrite mul1r -[l](ger0_norm (ltW lp)) -normrM ler_norml.
apply/andP; split; last exact (aer_cell_change near close).
have rev := aer_cell_change close near.
by rewrite (metric_sym u y) -[G u-G y]opprB mulNr lerNl in rev.
Qed.

Variables (A : R) (theta : X -> R).
Hypotheses (an : 0 <= A)
  (span : forall y, 0 <= theta y <= 1)
  (off : forall y, l <= mdist z y -> theta y = 0)
  (slope : forall y u, l* `|theta y-theta u| <= A*mdist y u).

(** Source for [aer_cell_signed]: blueprint eq:ct:gaussian-cells
    before eq:ct:cell-sum. The normalisation uses the Gaussian
    at the centre, with a constant independent of the scale. *)
Theorem aer_cell_signed :
  exists w : X -> R, aer_inward_signed_weight z l w /\
    forall y, J*(1+A+1)*w y = theta y*G y.
Proof.
have jp := mulr_gt0 (real_exponential_positive laws 1) (aer_gaussian_positive x m sp z).
exists (@aer_inward_product_test R X J A 1 theta G); split.
- exact (@aer_inward_product_signed R X z l J A 1 theta G lp jp an ler01
    span off slope aer_cell_value aer_cell_gaussian).
move=> y; rewrite /aer_inward_product_test /aer_inward_product_scale.
have cp : 0 < J*(1+A+1) by apply: mulr_gt0 jp _; move: an; lra.
by rewrite mulrC divfK ?gt_eqF.
Qed.
End SeparationCell.
