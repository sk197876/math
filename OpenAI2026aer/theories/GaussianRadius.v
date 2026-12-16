(** OpenAI (2026), Corollary 2.8. The radius at which
    the oscillation of the Gaussian exponent is bounded.
    See blueprint lt:weightedballs. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import CoveringFamilyUP MetricClosedBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianRadius.
Variables (R : realType) (X : metricType R).
Variables (x : X) (s : R).
Local Notation q y := (mdist x y / s).
Local Notation B := (@metric_open_ball R X).
Local Notation C := (@metric_closed_ball R X).

(** Source for [aer_gaussian_radius]: blueprint lt:weightedballs.
    Use this radius for the fourfold enlargement in Lemma 2.5. *)
Definition aer_gaussian_radius y := s/(1+q y).
Local Notation r := aer_gaussian_radius.
Hypothesis sp : 0 < s.

(** Source for [aer_gaussian_radius_range]: blueprint lt:weightedballs.
    The radius is at most the scale of the Gaussian. *)
Lemma aer_gaussian_radius_range y : 0 < r y <= s.
Proof.
have yn := divr_ge0 (mdist_ge0 x y) (ltW sp).
have pp : 0 < 1+q y by apply: (lt_le_trans ltr01); rewrite lerDl.
apply/andP; split; first exact (divr_gt0 sp pp).
rewrite /r ler_pdivrMr //.
by apply: (ler_peMr (ltW sp)); rewrite lerDl.
Qed.

(** Source for [aer_gaussian_radius_lower]: blueprint lt:weightedballs.
    On a bounded region the radii have a positive lower bound. *)
Lemma aer_gaussian_radius_lower (t : R) y :
  C x (t*s) y -> s/(1+t) <= r y.
Proof.
move=> near.
have yn := divr_ge0 (mdist_ge0 x y) (ltW sp).
have le : q y <= t by rewrite ler_pdivrMr //; exact near.
have yp : 0 < 1+q y by apply: (lt_le_trans ltr01); rewrite lerDl.
have tk := lerD (lexx 1) le.
have tp := lt_le_trans yp tk.
by rewrite /r (ler_pM2l sp) ler_pV2 // inE unitfE ?lt0r_neq0 ?tp ?yp.
Qed.

(** Source for [aer_gaussian_radius_double]: blueprint lt:weightedballs.
    Points at distance at most s have comparable radii. *)
Lemma aer_gaussian_radius_double y z :
  mdist y z <= s -> r y <= 2*r z.
Proof.
move=> near.
have yn := divr_ge0 (mdist_ge0 x y) (ltW sp).
have zn := divr_ge0 (mdist_ge0 x z) (ltW sp).
have yp : 0 < 1+q y by apply: (lt_le_trans ltr01); rewrite lerDl.
have zp : 0 < 1+q z by apply: (lt_le_trans ltr01); rewrite lerDl.
have le : q z <= q y + 1.
  rewrite ler_pdivrMr // mulrDl divfK ?gt_eqF // mul1r.
  exact (le_trans (metric_triangle x y z) (lerD (lexx _) near)).
rewrite /r [2*_]mulrCA -[s/(1+q y)]mul1r [1*_]mulrCA (ler_pM2l sp).
rewrite ler_pdivrMr // mulrAC ler_pdivlMr //; by lra.
Qed.

(** Source for [aer_gaussian_enclosure]: blueprint
    eq:lt:weighted-scalar. The enlargement adds one scale
    to the radius of the region. *)
Lemma aer_gaussian_enclosure (t : R) y :
  C x (t*s) y -> C y (r y) `<=` C x ((t+1)*s).
Proof.
move=> near z hz.
rewrite /metric_closed_ball /= mulrDl mul1r.
exact (le_trans (metric_triangle x y z) (lerD near
  (le_trans hz (andP (aer_gaussian_radius_range y)).2))).
Qed.
(** Source for [aer_gaussian_distance_change]: blueprint
    eq:lt:weighted-scalar. The change in the normalised
    distance is bounded by the normalised displacement. *)
Lemma aer_gaussian_distance_change y z :
  `|q y-q z| <= mdist y z/s.
Proof.
have ip : 0 < s^-1 by rewrite invr_gt0.
rewrite -mulrBl normrM (ger0_norm (ltW ip)) (ler_pM2r ip) ler_norml.
apply/andP; split.
- rewrite -opprB lerN2 lerBlDr addrC.
  exact (metric_triangle x y z).
rewrite lerBlDr addrC (metric_sym y z).
exact (metric_triangle x z y).
Qed.

(** Source for [aer_gaussian_square_change]: blueprint
    eq:lt:weighted-scalar. The square of the normalised
    distance changes by at most two on the enlargement. *)
Lemma aer_gaussian_square_change y z :
  mdist y z <= r y -> `|(q y)^+2-(q z)^+2| <= 2.
Proof.
move=> near.
have yn := divr_ge0 (mdist_ge0 x y) (ltW sp).
have zn := divr_ge0 (mdist_ge0 x z) (ltW sp).
have yp : 0 < 1+q y by apply: (lt_le_trans ltr01); rewrite lerDl.
have diff := aer_gaussian_distance_change y z.
have small : mdist y z/s <= 1.
  rewrite ler_pdivrMr // mul1r.
  exact (le_trans near (andP (aer_gaussian_radius_range y)).2).
have bound : mdist y z/s*(1+q y) <= 1.
  by rewrite mulrAC ler_pdivrMr // mul1r -ler_pdivlMr.
have le : q y+q z <= 2*(1+q y).
  have cap := le_trans diff small; rewrite ler_norml in cap.
  have lo := (andP cap).1.
  by lra.
rewrite subr_sqr normrM (ger0_norm (addr_ge0 yn zn)).
apply: (le_trans (ler_pM (normr_ge0 _) (addr_ge0 yn zn) diff le)).
rewrite mulrCA -[leRHS]mulr1.
exact (ler_wpM2l (ler0n R 2) bound).
Qed.
End GaussianRadius.
