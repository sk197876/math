(** Federer (1969), 5.2.4, pp. 537–538, measurable scalar lengths
    of the actual higher differentials on the ball. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets topology.
From Federer Require Import Hom InnerProductUP InnerNorm InnerMetric
  InnerOwnNormTopology HomeomorphismUP HilbertFormCompactness MetricClosedBalls CoveringFamilyUP
  RealNormUP NormMetric RealMetricBackground
  ContinuousMultilinearUP ContinuousMultilinearNorm NormClassOneUP NormClassZeroTopology
  BorelFunctionUP BorelContinuousRegion TopologicalBorel
  SobolevHilbertDifferential SobolevHilbertContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DifferentialLength.
Variable R : realType.
Variables X Y Z : lmodType R.
Variables (B : X -> X -> R) (C : Y -> Y -> R).
Hypotheses (hB : is_inner_product B) (hC : is_inner_product C).
Variables m i : nat.
Variable e : 'I_m -> X.
Variable ev : {ffun 'I_i -> X} -> Hom Z Y.
Variable NZ : Z -> R.
Local Notation NX := (inner_norm hB).
Local Notation NY := (inner_norm hC).
Hypothesis hZ : is_continuous_multilinear_space NX NY ev NZ.
Variables (b : inner_metric_space hB) (r : R) (D : X -> Z).
Local Notation A := (metric_open_ball b r).

(** Source for [sobolev_derivative_length_on_ball]: the Hilbert length
    of the higher differential on the ball in the definition used by
    Federer 5.2.4, p. 537. The value outside the ball is fixed to zero,
    as in the subset integrals of 2.4.10. *)
Definition sobolev_derivative_length_on_ball (x : inner_metric_space hB) : real_line_metric R :=
  if pselect (A x) then sobolev_hilbert_differential_length hC e ev (D x) else 0.

(** Source for [sobolev_derivative_length_on_ballE]: the length at a
    point of the open ball is the differential's normalized Hilbert
    length. Federer 5.2.4, pp. 537–538. *)
Lemma sobolev_derivative_length_on_ballE x :
  A x -> sobolev_derivative_length_on_ball x =
    sobolev_hilbert_differential_length hC e ev (D x).
Proof.
move=> hx; rewrite /sobolev_derivative_length_on_ball.
case: (pselect (A x))=> [ha|hn]; first by [].
exfalso; exact: hn hx.
Qed.

(** Source for [sobolev_derivative_length_on_ball_nonnegative]: the
    nonnegative scalar length used for the L2 norm in Federer
    5.2.4, p. 537. *)
Lemma sobolev_derivative_length_on_ball_nonnegative x :
  0 <= sobolev_derivative_length_on_ball x.
Proof.
rewrite /sobolev_derivative_length_on_ball; case: (pselect (A x))=> [ha|hn].
- exact: sobolev_hilbert_differential_length_nonnegative.
- exact: lexx.
Qed.

(** Source for [sobolev_differential_length_continuous_at_ball_point]:
    the higher differential has continuous Hilbert length wherever
    it is evaluated in the proof of Federer 5.2.4, p. 538. *)
Lemma sobolev_differential_length_continuous_at_ball_point :
  norm_class_zero NX NZ A D ->
  forall x, A x -> {for x, continuous (fun y : inner_metric_space hB =>
    (sobolev_hilbert_differential_length hC e ev (D y) : real_line_metric R))}.
Proof.
move=> hD x hx.
pose hN := inner_norm_real_norm hB.
pose hNZ := continuous_multilinear_norm_is_norm (inner_norm_real_norm hC) hZ.
have hDAt := @norm_class_zero_continuous_at R X Z NX NZ hN hNZ A D x hD hx.
have hIdentity : continuous (fun y : inner_metric_space hB =>
    (y : real_norm_metric_space hN)).
  exact: homeomorphism_continuous (inner_own_norm_homeomorphism hB).
have hComposition := continuous_comp (hIdentity x) hDAt.
exact: (continuous_comp hComposition
  (@sobolev_hilbert_differential_length_continuous R X Y Z NX hN C hC m i e ev NZ hZ (D x))).
Qed.

(** Source for [sobolev_derivative_length_on_ball_borel]: the
    differential-length integrands in Federer 5.2.4, p. 538, are
    Borel after extension by zero, so they are legitimate integrands
    for the restricted Lebesgue measure. *)
Lemma sobolev_derivative_length_on_ball_borel :
  norm_class_zero NX NZ A D -> is_borel_function sobolev_derivative_length_on_ball.
Proof.
move=> hD; apply: borel_continuous_region_extension.
- exact: open_borel_set (metric_open_ball_open b r).
- exact: sobolev_differential_length_continuous_at_ball_point hD.
Qed.

(** Source for [sobolev_derivative_length_on_ball_continuous]:
    at an actual point of the ball, the continuous differential length
    agrees with its local integrand. Federer 5.2.4, p. 538. *)
Lemma sobolev_derivative_length_on_ball_continuous :
  norm_class_zero NX NZ A D ->
  forall x, A x -> {for x, continuous sobolev_derivative_length_on_ball}.
Proof.
move=> hD x hx U hU.
rewrite (sobolev_derivative_length_on_ballE hx) in hU.
have hAt := @sobolev_differential_length_continuous_at_ball_point hD x hx.
have hCvg := hAt U hU.
have hOpen := metric_open_ball_open b r.
rewrite openE in hOpen.
have hA := hOpen x hx.
change (nbhs x (fun y : inner_metric_space hB => U (sobolev_derivative_length_on_ball y))).
have hBoth := @filterI _ _ (nbhs_filter x) _ _ hA hCvg.
apply: (@filterS _ _ (nbhs_filter x) _ _ _ hBoth).
by move=> y [hy hUy]; rewrite (sobolev_derivative_length_on_ballE hy).
Qed.
End DifferentialLength.
