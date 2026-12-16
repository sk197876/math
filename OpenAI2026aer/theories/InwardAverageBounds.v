(** OpenAI (2026), Lemma 8.1. Normalisation of the comparison test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import EuclideanBallVolume CubicalRetractionIntegralWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section InwardAverageBounds.
Variables (R : realType) (m : nat).
Local Notation c := (1/4:R).
Local Notation w := (euclidean_unit_ball_volume R m).
Local Notation volume x := (w*x^+m).
Variable Q : R.
Local Notation K := (1+Q*(m%:R*3)).
Local Notation base r := (c^+m*volume r).
Local Notation err e r := (K*e*volume r).
Hypothesis q1 : 1 <= Q.


(** Source for [aer_inward_average_window]: blueprint eq:in:localscalar.
    The displacement can enlarge the relative radius by
    three times the tolerance. Keep the error in the density
    separate from the error in the radius. *)
Lemma aer_inward_average_window (q r e x y : R) :
  0 <= q <= Q -> 0 < r -> 0 < e -> 0 <= x <= 1 ->
  `|x-c| <= 3*e -> `|y-q| <= e ->
  `|y*volume (x*r)-q*base r| <= err e r.
Proof.
move=> /andP[qn qq] rp ep span dx dy.
have pos := mulr_gt0 (euclidean_unit_ball_volumeE R m).2 (exprn_gt0 m rp).
have eqn : y*volume (x*r)-q*base r = ((y-q)*x^+m+q*(x^+m-c^+m))*volume r.
  by rewrite exprMn; ring.
rewrite eqn normrM (gtr0_norm pos).
apply: (ler_wpM2r (ltW pos)).
have /andP[xn x1] := span.
have unit0 : 0 <= c <= 1 by apply/andP; split; lra.
have power := le_trans (unit_power_lipschitz m span unit0) (ler_wpM2l (ler0n R m) dx).
have high : x^+m <= 1 by rewrite -[1](expr1n R m); exact (lerXn2r m xn ler01 x1).
apply: (le_trans (ler_normD _ _)).
rewrite !normrM (ger0_norm (exprn_ge0 m xn)) (ger0_norm qn).
apply: (le_trans (lerD (le_trans (ler_piMr (normr_ge0 _) high) dy)
  (ler_pM qn (normr_ge0 _) qq power))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

Local Notation lo e := (c-2*e).
Local Notation hi e := (c+3*e).
Local Notation box q r e v :=
  ((q-e)*volume (lo e*r) <= v <= (q+e)*volume (hi e*r)).

(** Source for [aer_inward_average_error]: blueprint eq:in:localscalar.
    The test equals one on the smaller ball and vanishes
    beyond the larger ball. *)
Lemma aer_inward_average_error (q r e v : R) :
  0 <= q <= Q -> 0 < r -> 0 < e <= 1/32 ->
  box q r e v -> `|v-q*base r| <= err e r.
Proof.
move=> span rp /andP[ep small] /andP[lower upper].
have left : `|(q-e)*volume (lo e*r)-q*base r| <= err e r.
  by apply: (aer_inward_average_window span rp ep); rewrite ?ler_norml; apply/andP; split; lra.
have right : `|(q+e)*volume (hi e*r)-q*base r| <= err e r.
  by apply: (aer_inward_average_window span rp ep); rewrite ?ler_norml; apply/andP; split; lra.
move: left; rewrite ler_norml=> /andP[ll _].
move: right; rewrite ler_norml=> /andP[_ rr].
by rewrite ler_norml; apply/andP; split; lra.
Qed.

(** Source for [aer_inward_average_constants]: blueprint eq:in:localscalar.
    Choose a single tolerance for both density comparisons.
    Normalising by the reference integral costs a fixed factor
    times the reciprocal of the mth power of the radius. *)
Theorem aer_inward_average_constants :
  exists e F : R, [ /\ 0 < e <= 1/32, 0 < F &
    forall r a M H, 0 < r -> a*r^+m = 1 ->
      box Q r e M -> box 1 r e H ->
      [ /\ 0 < H, 1/H <= F*a & `|M/H-Q| <= 1/4 ] ].
Proof.
have qp := lt_le_trans ltr01 q1.
have qn := ltW qp.
have cp : 0 < c by lra.
have vp := exprn_gt0 m cp.
have wp := (euclidean_unit_ball_volumeE R m).2.
have kp : 0 < K by rewrite ltr_wpDr // !mulr_ge0 ?ler0n.
have dp := mulr_gt0 kp (addr_gt0 ltr01 qp).
pose e := Num.min (1/32) (c^+m/8/(K*(1+Q))).
have ep : 0 < e by rewrite /e lt_min !divr_gt0.
have small : e <= 1/32 by rewrite /e ge_min lexx.
have gain : K*e*(1+Q) <= c^+m/8.
  have le : e <= c^+m/8/(K*(1+Q)) by rewrite /e ge_min lexx orbT.
  by rewrite ler_pdivlMr // in le; rewrite mulrAC mulrC.
have k0 := mulr_gt0 kp ep.
have step : K*e <= c^+m/8.
  by apply: (le_trans _ gain); apply: (ler_peMr (ltW k0)); lra.
exists e,(2/(c^+m*w)); split; first by rewrite ep small.
- by rewrite divr_gt0 // mulr_gt0.
move=> r a M H rp one numerator denominator.
have rn := exprn_gt0 m rp.
have vol := mulr_gt0 wp rn.
have range : 0 < e <= 1/32 by rewrite ep small.
have high := aer_inward_average_error (andb_true_intro (conj qn (lexx _))) rp range numerator.
have low := aer_inward_average_error (andb_true_intro (conj ler01 q1)) rp range denominator.
rewrite [1*base r]mul1r in low.
have main := mulr_gt0 vp vol.
have tiny := ler_wpM2r (ltW vol) step.
have eqn : c^+m/8*volume r = base r/8 by ring.
rewrite eqn in tiny.
have h0 : base r/2 <= H by rewrite ler_norml in low; move/andP: low=> [le _]; lra.
have hp : 0 < H by lra.
split=> //.
- rewrite ler_pdivrMr // [2/(_*_)*a]mulrAC [2*a/(_*_)*H]mulrAC ler_pdivlMr ?mulr_gt0 //.
  rewrite -(ler_pM2r rn).
  have eq0 : 2*a*H*r^+m = 2*H*(a*r^+m) by ring.
  have eq1 : 1*(c^+m*w)*r^+m = base r by ring.
  by rewrite eq0 eq1 one mulr1 [2*H]mulrC -ler_pdivrMr ?ltr0n.
have compare := ler_wpM2r (ltW vol) gain.
rewrite eqn in compare.
have tri : `|M-Q*H| <= err e r + Q*err e r.
  have eq0 : M-Q*H = M-Q*base r + Q*(base r-H) by ring.
  rewrite eq0; apply: (le_trans (ler_normD _ _)).
  by rewrite normrM (gtr0_norm qp) [ `|base r-H|]distrC; exact (lerD high (ler_wpM2l qn low)).
have eq2 : err e r + Q*err e r = K*e*(1+Q)*volume r by ring.
rewrite eq2 in tri.
rewrite -(ler_pM2r hp) -{2}(gtr0_norm hp) -normrM mulrBl divfK ?gt_eqF //.
clear -tri compare h0; lra.
Qed.
End InwardAverageBounds.
