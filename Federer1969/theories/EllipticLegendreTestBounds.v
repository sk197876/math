(** Federer (1969), 5.2.3, p. 534: elementary bounds for
    the gradient of a test, used in the Fourier argument for
    the converse of the Legendre necessity: a radius for the
    support, a supremum bound and uniform continuity of the
    gradient, and the integral of its norm. Compactness is
    used as in 2.2.5, pp. 62–63. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP NormMetric
  RealMetricBackground NormDifferentialUP NormClassOneUP NormRegularity
  NormClassZeroTopology NormOpenDomainLaws ScalarNormExtendedEmbedding
  MetricClosedBalls CompactMaximum MetricPairDistance TopologicalProductMaps
  CompactUniformContinuity EuclideanClosedBallCompact SmoothCompactSet
  CurrentMapDifferential EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext MeasureIntegralUP SummableRealFunctionUP
  NormCompactScalarSummability EllipticSystemForms EllipticTestGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TestBounds.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun t : R^o => `|t|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).

(** Source for [legendre_compact_radius]: a compact set
    lies in a ball about the origin, Federer 2.2.5, p. 62,
    used in 5.2.3, p. 534. *)
Lemma legendre_compact_radius (K : set X) :
  compact [set x : T | K x] ->
  exists R0 : R, 0 < R0 /\ forall x, K x -> NX x <= R0.
Proof.
move=> hK.
case: (pselect (exists x, K x))=> [[x0 hx0]|hne]; last first.
  by exists 1; split=> // x hx; exfalso; apply: hne; exists x.
have hpair : continuous (fun x : T => ((0 : T), x)).
  apply: topological_pair_continuous; first exact: cst_continuous.
  by move=> x.
have hc : continuous (fun x : T => (mdist (0 : T) x : real_line_metric R)).
  move=> x.
  exact (continuous_comp (hpair x)
    (@metric_pair_distance_continuous R T ((0 : T), x))).
have hne : [set x : T | K x] !=set0 by exists x0.
have [x [hx hmax]] := continuous_compact_maximum hne hK hc.
exists (mdist (0 : T) x + 1); split.
  have := @mdist_ge0 R T (0 : T) x; lra.
move=> y hy; have := hmax y hy.
rewrite !inner_metric_distanceE !sub0r !(inner_normN hX) => h; lra.
Qed.

Variable theta : X -> Y.
Hypothesis hTest : is_elliptic_system_test setT theta.
Local Notation D := (@current_map_differential R m k setT theta).

(** Source for [legendre_gradient_norm_class_zero]: the
    norm of the gradient of a test is continuous, Federer
    3.1.1, p. 210, used in 5.2.3, p. 534. *)
Lemma legendre_gradient_norm_class_zero :
  norm_class_zero NX NR setT (fun x => N (D x)).
Proof.
have hD := elliptic_gradient_hilbert_continuous (hTest.1 1%N).
move=> a ha; have [hI hNear] := hD a ha; split=> // e he.
have [d [hd hb]] := hNear e he; exists d; split=> // h hh hn.
apply: le_lt_trans (hb h hh hn).
have h1 := inner_norm_triangle hH (D (a + h) - D a) (D a).
have h2 := inner_norm_triangle hH (D a - D (a + h)) (D (a + h)).
rewrite subrK in h1; rewrite subrK -opprB (inner_normN hH) in h2.
change (`|N (D (a + h)) - N (D a)| <= N (D (a + h) - D a)).
rewrite ler_norml; apply/andP; split; lra.
Qed.

(** Source for [legendre_gradient_bound]: the gradient of
    a test is bounded, Federer 2.2.5, p. 62, used in 5.2.3,
    p. 534. *)
Lemma legendre_gradient_bound : exists M : R, 0 <= M /\ forall x, N (D x) <= M.
Proof.
have [_ [K0 [hK0 [_ hOff]]]] := hTest.
have hDOff := @elliptic_test_gradient_support R m k theta K0 hK0 hOff.
have hcN := legendre_gradient_norm_class_zero.
have hc : continuous (fun x : T => (N (D x) : real_line_metric R)).
  move=> x.
  have h1 := @euclidean_distribution_inner_to_norm R m x.
  have h2 := @norm_class_zero_continuous_at R X R^o NX NR GX GR setT
    (fun x => N (D x)) x hcN Logic.I.
  have h3 := @scalar_norm_real_identity_continuous R (N (D x)).
  exact: (continuous_comp h1 (continuous_comp h2 h3)).
case: (pselect (exists x, K0 x))=> [[x0 hx0]|hne]; last first.
  exists 0; split=> // x.
  rewrite hDOff ?inner_norm0 // => hx; apply: hne; by exists x.
have hne : [set x : T | K0 x] !=set0 by exists x0.
have [x [hx hmax]] := continuous_compact_maximum hne hK0 hc.
exists (N (D x)); split; first exact: inner_norm_nonnegative.
move=> y; case: (pselect (K0 y))=> hy; first exact: hmax y hy.
by rewrite hDOff // inner_norm0 inner_norm_nonnegative.
Qed.

(** Source for [legendre_gradient_uniform]: the gradient
    of a test is uniformly continuous at the points where it
    does not vanish, Federer 2.2.5, pp. 62–63, as in
    3.1.15, p. 228, used in 5.2.3, p. 534. *)
Lemma legendre_gradient_uniform (eps : R) : 0 < eps ->
  exists del : R, 0 < del /\
    forall x y, D x <> 0 -> NX (x - y) < del -> N (D y - D x) <= eps.
Proof.
move=> he.
have [_ [K0 [hK0 [_ hOff]]]] := hTest.
have hDOff := @elliptic_test_gradient_support R m k theta K0 hK0 hOff.
have [R0 [hR0 hK0R]] := legendre_compact_radius hK0.
pose K1 := metric_closed_ball (0 : T) (R0 + 1).
have hK1 : compact K1 := @euclidean_closed_metric_ball_compact R m 0 (R0 + 1).
have hD := elliptic_gradient_hilbert_continuous (hTest.1 1%N).
have hpt a : K1 a -> forall e : R, 0 < e -> exists d : R, 0 < d /\
    forall b, K1 b -> mdist a b < d ->
      mdist (D a : inner_metric_space hH) (D b : inner_metric_space hH) < e.
  move=> _ e0 he0; have [_ hNear] := hD a Logic.I.
  have [d [hd hb]] := hNear e0 he0.
  exists d; split=> // b _ hab.
  rewrite inner_metric_distanceE -opprB (inner_normN hH).
  rewrite inner_metric_distanceE -opprB (inner_normN hX) in hab.
  have := hb (b - a) Logic.I hab.
  by rewrite addrCA subrr addr0.
have [d [hd hU]] := compact_uniform_continuity hK1 hpt he.
exists (Num.min d 1); split; first by rewrite lt_min hd ltr01.
move=> x y hx hxy.
have hxK : K0 x.
  by case: (pselect (K0 x))=> // hn; exfalso; exact: hx (hDOff x hn).
have hxR := hK0R x hxK.
move: hxy; rewrite lt_min => /andP [hxd hx1].
have hK1x : K1 x.
  rewrite /K1 /metric_closed_ball /= inner_metric_distanceE sub0r.
  rewrite (inner_normN hX).
  lra.
have hK1y : K1 y.
  rewrite /K1 /metric_closed_ball /= inner_metric_distanceE sub0r.
  rewrite (inner_normN hX).
  have ht := inner_norm_triangle hX x (y - x).
  rewrite addrC subrK in ht.
  have : NX (y - x) = NX (x - y) by rewrite -opprB (inner_normN hX).
  lra.
have hxy' : mdist (x : T) (y : T) < d by rewrite inner_metric_distanceE.
have := hU x y hK1x hK1y hxy'.
rewrite inner_metric_distanceE -opprB (inner_normN hH) => h.
exact: ltW h.
Qed.

(** Source for [legendre_gradient_integral]: the norm of
    the gradient of a test is summable, Federer 4.1.1,
    p. 346, used in 5.2.3, p. 534. *)
Lemma legendre_gradient_integral :
  exists Lam : R,
    is_measure_integral mu (real_total_integrand (fun x : T => N (D x))) Lam%:E.
Proof.
have [_ [K0 [hK0 [_ hOff]]]] := hTest.
have hDOff := @elliptic_test_gradient_support R m k theta K0 hK0 hOff.
have hKN := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK0.
change (@compact (real_norm_metric_space GX) ((fun x : X => x) @` K0)) in hKN.
rewrite image_id in hKN.
pose K := @Build_smooth_compact_set R X NX GX (fun _ => True) K0
  (fun _ _ => Logic.I) hKN.
pose hm := euclidean_lebesgue_is_measure R m.
have hNOff x : ~ smooth_compact_carrier K x -> N (D x) = 0.
  by move=> hx; rewrite hDOff // inner_norm0.
have [a ha] := @norm_compact_scalar_summable R X NX GX mu hm
  (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m) K
  (fun x => N (D x)) legendre_gradient_norm_class_zero hNOff.
by exists a.
Qed.
End TestBounds.
