(** Federer (1969), 4.2.1, printed p. 395: elementary bounds for the
    inward shifted trapezoids used before scalar smoothing.  The uniform
    approximation error has the sharp coefficient e/h.  The closed-ball
    plateau lemmas apply to every radius at most e. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import RealMetricBackground LipschitzUP LipschitzBasic
  CurrentSliceMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTrapezoidBounds.
Variable R : realType.

(** The shifted trapezoid vanishes up to its inward shifted breakpoint. *)
Lemma current_slice_inset_trapezoid_below (h e r t : R) :
  0 < h -> 0 < e -> 2*e < h -> t <= r+e ->
  current_slice_inset_trapezoid h e r t = 0.
Proof.
move=> hh he hhe htr.
rewrite /current_slice_inset_trapezoid.
by apply: current_slice_trapezoid_below; lra.
Qed.

(** The shifted trapezoid is one from r+h-e onwards. *)
Lemma current_slice_inset_trapezoid_above (h e r t : R) :
  0 < h -> 0 < e -> 2*e < h -> r+h-e <= t ->
  current_slice_inset_trapezoid h e r t = 1.
Proof.
move=> hh he hhe htr.
rewrite /current_slice_inset_trapezoid.
have hAbove : (r+e)+(h-2*e) <= t by lra.
by rewrite current_slice_trapezoid_above //; lra.
Qed.

(** In particular, the shifted trapezoid vanishes below the original
    breakpoint r. *)
Lemma current_slice_inset_trapezoid_below_original (h e r t : R) :
  0 < h -> 0 < e -> 2*e < h -> t <= r ->
  current_slice_inset_trapezoid h e r t = 0.
Proof.
move=> hh he hhe htr.
by apply: current_slice_inset_trapezoid_below=>//; lra.
Qed.

(** In particular, the shifted trapezoid is one above the original upper
    breakpoint r+h. *)
Lemma current_slice_inset_trapezoid_above_original (h e r t : R) :
  0 < h -> 0 < e -> 2*e < h -> r+h <= t ->
  current_slice_inset_trapezoid h e r t = 1.
Proof.
move=> hh he hhe htr.
by apply: current_slice_inset_trapezoid_above=>//; lra.
Qed.

(** The reciprocal-width Lipschitz bound of the shifted trapezoid. *)
Lemma current_slice_inset_trapezoid_lipschitz (h e r t s : R) :
  0 < h -> 0 < e -> 2*e < h ->
  `|current_slice_inset_trapezoid h e r t-
    current_slice_inset_trapezoid h e r s| <= `|t-s|/(h-2*e).
Proof.
move=> hh he hhe.
have hWidth : 0 < h-2*e by lra.
pose A : R := (`|t-(r+e)| - `|s-(r+e)|) -
  (`|t-(r+e)-(h-2*e)| - `|s-(r+e)-(h-2*e)|).
have hDiff : current_slice_inset_trapezoid h e r t-
    current_slice_inset_trapezoid h e r s = A/(2*(h-2*e)).
  by rewrite /current_slice_inset_trapezoid /current_slice_trapezoid /A; ring.
have hDen : 0 < 2*(h-2*e) by lra.
have hFirst := ler_dist_dist (t-(r+e)) (s-(r+e)).
have hSecond := ler_dist_dist (t-(r+e)-(h-2*e)) (s-(r+e)-(h-2*e)).
have hFirstDiff : (t-(r+e))-(s-(r+e)) = t-s by ring.
have hSecondDiff : (t-(r+e)-(h-2*e))-(s-(r+e)-(h-2*e)) = t-s by ring.
rewrite hFirstDiff in hFirst; rewrite hSecondDiff in hSecond.
have hNum : `|A| <= 2*`|t-s|.
  have hTriangle := ler_normB (`|t-(r+e)| - `|s-(r+e)|)
    (`|t-(r+e)-(h-2*e)| - `|s-(r+e)-(h-2*e)|).
  have hSum := lerD hFirst hSecond.
  have hEq : `|t-s|+`|t-s| = 2*`|t-s| by ring.
  rewrite hEq in hSum.
  exact: le_trans hTriangle hSum.
have hInv : 0 <= (2*(h-2*e))^-1 by rewrite invr_ge0; exact: ltW hDen.
have hProduct := ler_wpM2r hInv hNum.
have hScale : 2*`|t-s|/(2*(h-2*e)) = `|t-s|/(h-2*e) by field; lra.
rewrite hScale in hProduct.
rewrite hDiff normf_div (ger0_norm (ltW hDen)); exact: hProduct.
Qed.

(** The same Lipschitz bound in the project's metric interface. *)
Lemma current_slice_inset_trapezoid_metric_lipschitz_bound (h e r : R) :
  0 < h -> 0 < e -> 2*e < h ->
  @is_metric_lipschitz_bound R (real_line_metric R) (real_line_metric R) setT
    (fun t : real_line_metric R =>
      (current_slice_inset_trapezoid h e r t : real_line_metric R))
    (h-2*e)^-1.
Proof.
move=> hh he hhe; split.
- by rewrite invr_ge0; lra.
- move=> t s _ _; rewrite !real_line_metric_distanceE.
  change (is_true (`|current_slice_inset_trapezoid h e r (t:R)-
    current_slice_inset_trapezoid h e r (s:R)| <=
    (h-2*e)^-1*`|(t:R)-s|)).
  have hScale : (h-2*e)^-1*`|(t:R)-s| = `|(t:R)-s|/(h-2*e) by ring.
  rewrite hScale.
  exact: current_slice_inset_trapezoid_lipschitz.
Qed.

(** The sharp uniform error relative to the literal trapezoid.  Equality
    holds at both inward shifted breakpoints. *)
Theorem current_slice_inset_trapezoid_error_bound (h e r t : R) :
  0 < h -> 0 < e -> 2*e < h ->
  `|current_slice_inset_trapezoid h e r t-current_slice_trapezoid h r t| <=
    e/h.
Proof.
move=> hh he hhe.
have hWidth : 0 < h-2*e by lra.
have hErrorNonnegative : 0 <= e/h by apply: divr_ge0; lra.
have hScale : e/h*h = e by field; lra.
case: (leP t r)=>htr.
- have hI := current_slice_inset_trapezoid_below_original hh he hhe htr.
  have hO := current_slice_trapezoid_below hh htr.
  by rewrite hI hO subrr normr0.
- case: (leP t (r+e))=>htLeft.
  + have hI := current_slice_inset_trapezoid_below hh he hhe htLeft.
    have htMiddle : r <= t <= r+h by apply/andP; split; lra.
    have hO := current_slice_trapezoid_middle hh htMiddle.
    rewrite hI hO sub0r normrN normf_div (ger0_norm (ltW hh))
      ler_pdivrMr // hScale ger0_norm; lra.
  + case: (leP t (r+h-e))=>htRight.
    * have htInsetMiddle : r+e <= t <= (r+e)+(h-2*e).
        by apply/andP; split; lra.
      have htOriginalMiddle : r <= t <= r+h by apply/andP; split; lra.
      have hI := current_slice_trapezoid_middle hWidth htInsetMiddle.
      have hO := current_slice_trapezoid_middle hh htOriginalMiddle.
      have hEq : (t-(r+e))/(h-2*e)-(t-r)/h =
          (e*(2*(t-r)-h))/(h*(h-2*e)) by field; lra.
      have hDen : 0 < h*(h-2*e) by nra.
      have hDenScale : e/h*(h*(h-2*e)) = e*(h-2*e) by field; lra.
      rewrite /current_slice_inset_trapezoid hI hO hEq normf_div
        (ger0_norm (ltW hDen)) ler_pdivrMr // hDenScale normrM
        (ger0_norm (ltW he)).
      apply: ler_wpM2l; first exact: ltW he.
      by rewrite ler_norml; apply/andP; split; lra.
    * case: (leP t (r+h))=>htOriginal.
      -- have hI := current_slice_inset_trapezoid_above hh he hhe (ltW htRight).
         have htMiddle : r <= t <= r+h by apply/andP; split; lra.
         have hO := current_slice_trapezoid_middle hh htMiddle.
         have hEq : 1-(t-r)/h = (r+h-t)/h by field; lra.
         rewrite hI hO hEq normf_div (ger0_norm (ltW hh)) ler_pdivrMr //
           hScale ger0_norm; lra.
      -- have hI := current_slice_inset_trapezoid_above_original hh he hhe
           (ltW htOriginal).
         have hO := current_slice_trapezoid_above hh (ltW htOriginal).
         by rewrite hI hO subrr normr0.
Qed.

(** Below the strict band, the inset trapezoid is zero on every closed
    scalar ball of radius at most e. *)
Lemma current_slice_inset_trapezoid_closed_ball_zero
    (h e r q d t : R) :
  0 < h -> 0 < e -> 2*e < h -> q <= r -> 0 <= d -> d <= e ->
  `|t-q| <= d -> current_slice_inset_trapezoid h e r t = 0.
Proof.
move=> hh he hhe hqr hd hde hdist.
apply: current_slice_inset_trapezoid_below=>//.
move: hdist; rewrite ler_norml=>/andP [hLower hUpper]; lra.
Qed.

(** Above the strict band, the inset trapezoid is one on every closed
    scalar ball of radius at most e. *)
Lemma current_slice_inset_trapezoid_closed_ball_one
    (h e r q d t : R) :
  0 < h -> 0 < e -> 2*e < h -> r+h <= q -> 0 <= d -> d <= e ->
  `|t-q| <= d -> current_slice_inset_trapezoid h e r t = 1.
Proof.
move=> hh he hhe hqr hd hde hdist.
apply: current_slice_inset_trapezoid_above=>//.
move: hdist; rewrite ler_norml=>/andP [hLower hUpper]; lra.
Qed.

End SliceTrapezoidBounds.
