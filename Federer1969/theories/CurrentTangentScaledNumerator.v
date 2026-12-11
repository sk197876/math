(** Federer (1969), 4.3.17(1), p. 458. The original signed
    ball numerator divided by alpha(m)r^m converges to the
    product of the actual orientation quotient and metric density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal lra ring topology.
From Federer Require Import MetricDensities PositiveRadiusFiniteApproximation
  BallIntegralQuotientLimitUP EuclideanBallVolume MeasureSubsetIntegral
  PartialFunctionUP MeasureUP
  ExtendedRealOrderTopology MetricClosedBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [current_tangent_scaled_product_error]: the finite
    product bound for the signed density in the comparison on
    p. 458, derived from the two original small-radius quotients. *)
Local Lemma current_tangent_scaled_product_error (R : realType)
    (a b u v e : R) :
  0 <= e -> e <= 1 -> `|u - a| <= e -> `|v - b| <= e ->
  `|u * v - a * b| <= (`|a| + `|b| + 1) * e.
Proof.
move=> he he1 hU hV.
have eP : u * v - a * b = (u - a) * v + a * (v - b) by ring.
have hv : `|v| <= `|b| + 1.
  have h := ler_normD (v - b) b.
  rewrite subrK in h; apply: le_trans h _; lra.
rewrite eP.
apply: le_trans (ler_normD _ _) _.
rewrite !normrM.
have h1 : `|u - a| * `|v| <= e * (`|b| + 1).
  exact: le_trans (ler_wpM2r (normr_ge0 v) hU) (ler_wpM2l he hv).
have h2 : `|a| * `|v - b| <= `|a| * e := ler_wpM2l (normr_ge0 a) hV.
apply: le_trans (lerD h1 h2) _.
by rewrite [e * _]mulrC -mulrDl [(`|b| + 1) + `|a|]addrC addrA.
Qed.

(** Source for [current_tangent_scaled_numerator_limit]: the
    exact signed product of metric density and original quotient
    used in the proof of 4.3.17(1), p. 458. *)
Lemma current_tangent_scaled_numerator_limit (R : realType)
    (X : metricType R) m (mu : set X -> \bar R)
    (f : partial_function X (extended_real_line R)) (a : X) (d l : R) :
  partial_function_graph (@metric_density R X m mu) a d%:E ->
  @is_ball_integral_quotient_limit R X mu f a l ->
  forall eps : R, 0 < eps -> exists L : R, 0 < L /\
    forall r : R, 0 < r -> r < L -> exists J : R,
      is_measure_subset_integral mu (metric_closed_ball a r) f J%:E /\
      `|J / (euclidean_unit_ball_volume R m * r ^+ m) - d * l| < eps.
Proof.
move=> [hU hL] hQuot eps hE.
pose c := `|d| + `|l| + 1.
have hC : 0 < c by rewrite /c; have := normr_ge0 d; have := normr_ge0 l; lra.
pose e := Num.min 1 (eps / (2 * c)).
have hC2 : 0 < 2 * c by rewrite mulr_gt0 ?ltr0n.
have he : 0 < e by rewrite /e lt_min ltr01 divr_gt0.
have he1 : e <= 1 by rewrite /e ge_min lexx.
have heps : c * e < eps.
  have h : e <= eps / (2 * c).
    by rewrite /e ge_min lexx orbT.
  move: h; rewrite (ler_pdivlMr _ _ hC2) => h.
  have h' : (0 : R) <= c * e := mulr_ge0 (ltW hC) (ltW he).
  nra.
have [aU [haU hAU]] := @positive_radius_upper_finite_approximation R
  (@metric_ball_density R X m mu a) d e ltac:(by rewrite -hU) he.
have [aL [haL hAL]] := @positive_radius_lower_finite_approximation R
  (@metric_ball_density R X m mu a) d e ltac:(by rewrite -hL) he.
have [b [hb hB]] := hQuot e he.
pose L := Num.min (Num.min aU aL) b.
have hL0 : 0 < L by rewrite /L !lt_min haU haL hb.
exists L; split=> // r hr hRL.
have hLU : L <= aU.
  apply: le_trans (_ : L <= Num.min aU aL) _.
  - by rewrite /L ge_min lexx.
  by rewrite ge_min lexx.
have hLL : L <= aL.
  apply: le_trans (_ : L <= Num.min aU aL) _.
  - by rewrite /L ge_min lexx.
  by rewrite ge_min lexx orbT.
have hLb : L <= b by rewrite /L ge_min lexx orbT.
have hrU : 0 < r < aU.
  by apply/andP; split=> //; exact: lt_le_trans hRL hLU.
have hrL : 0 < r < aL.
  by apply/andP; split=> //; exact: lt_le_trans hRL hLL.
have [J [mass [hMass [hMassP [hI hErr]]]]] := hB r hr (lt_le_trans hRL hLb).
exists J; split; first exact hI.
pose w := euclidean_unit_ball_volume R m * r ^+ m.
have hw : 0 < w := metric_ball_density_denominator_positive m hr.
have hU' := hAU r hrU.
have hL' := hAL r hrL.
rewrite /metric_ball_density hMass -/w inver (gt_eqF hw) -EFinM lee_fin
  in hU' hL'.
have hW : `|mass / w - d| <= e.
  have hlo : d-e <= mass / w := hL'.
  have hup : mass / w <= d+e := hU'.
  rewrite ler_norml; apply/andP; split.
  - have h := lerD hlo (lexx (-d)).
    by move: h; rewrite (addrAC d (-e) (-d)) subrr add0r.
  have h := lerD hup (lexx (-d)).
  by move: h; rewrite (addrAC d e (-d)) subrr add0r.
have eJ : J / w = (mass / w) * (J / mass).
  by field; rewrite ?(gt_eqF hMassP) ?(gt_eqF hw).
rewrite eJ.
exact: le_lt_trans (current_tangent_scaled_product_error (ltW he)
  he1 hW (ltW hErr)) heps.
Qed.
