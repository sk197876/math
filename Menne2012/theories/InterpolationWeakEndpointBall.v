(** Menne (2012), Lemma 6.3, pp. 37–38, for a bounded
    scalar representative with m = 2 and zeta = xi = 1,
    q = s = 2. Use the same convex insets as for the
    subcritical estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP CoveringFamilyUP
  MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Menne2012 Require Import InterpolationWeakStrongBall InterpolationEndpointLtwoPatch InterpolationCoverScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationWeakEndpointBall.
Variable R : realType.
Local Notation IP := (@euclidean_inner_productP R 2).
Local Notation X := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation Leb := (@euclidean_lebesgue_measure R 2).
Local Notation omega := (@euclidean_unit_ball_volume R 2).
Variables (a : X) (r lambda : R) (A : set X) (u f : X -> R) (w : 'I_2 -> X -> R).
Local Notation U := (@metric_open_ball R X a r).
Local Notation rho := (@menne_6_3_cover_scale R 2 lambda).
Local Notation L S q := (total_scalar_lp (measure_restrict Leb S) (q:R)%:E).
Local Notation N S q := (finite_total_scalar_lp_norm (measure_restrict Leb S) (q:R)%:E).
Local Notation W w x := ([ffun j : 'I_2 => w j x] : X).
Local Notation K := (2*omega).
Local Notation Gamma := ((64*real_power K (2:R)^-1+4*real_power (2*K) (2:R)^-1)/2).
Hypothesis interior_U : forall x, U x -> norm_domain_interior NX (U : set Y) x.

Theorem menne_6_3_ltwo_endpoint_scalar_ball (M : R) :
  0 < lambda -> 0 < r -> lambda <= omega*r^+2/2 ->
  measure_measurable Leb A -> A `<=` U -> (Leb (U `\` A) <= lambda%:E)%E ->
  L U 1 u -> L U 2 f -> 0 <= M -> (forall x, `|u x| <= M) ->
  (forall x, 0 <= f x) -> (forall x, U x -> NX (W w x) <= f x) ->
  (forall j, @has_weak_derivative R 2 (U : set Y) interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  L U 2 u /\ N U 2 u <=
    ((2:R)^+9*(Gamma*omega^-1*(2:R)^+8))*real_power lambda (2:R)^-1*N U 2 f +
    (2:R)^+12*real_power lambda (- (2:R)^-1)*N A 1 u.
Proof.
move=> lambda0 r0 lambda_cap measured_A AU missing Lu Lf M0 bounded f0 grad weak.
have Gamma0 : 0 <= Gamma.
  exact: (divr_ge0 (addr_ge0 (mulr_ge0 (ler0n R 64) (real_power_nonnegative _ _))
    (mulr_ge0 (ler0n R 4) (real_power_nonnegative _ _))) (ler0n R 2)).
have two1 : 1 <= (2:R) by rewrite ler1n.
have p_range := andb_true_intro (conj (lexx (1:R)) two1).
have half := splitr (1:R); rewrite mul1r in half.
have diff_exp : (1:R)^-1-(2:R)^-1 = (2:R)^-1 by rewrite invr1; lra.
have lower_exp : (2:R)^-1-1 = - (2:R)^-1 by lra.
suff estimate : L U 2 u /\ N U 2 u <=
    ((2:R)^+9*(Gamma*omega^-1*(2:R)^+8))*real_power lambda ((1:R)^-1-(2:R)^-1)*N U 2 f +
    (2:R)^+12*real_power lambda ((2:R)^-1-1)*N A 1 u.
  by move: estimate; rewrite diff_exp lower_exp.
apply: (@menne_6_3_ltwo_weak_scalar_ball_from_convex R 2 a r lambda 1 A u f w interior_U Gamma
  (ltn0Sn 1) p_range Gamma0 lambda0 r0 lambda_cap measured_A AU missing Lu Lf grad weak).
move=> V F v z mass interior_V diam0 z0 v0 open_V convex_V measured_F FV diameter LV LF Lf_V bound_V weak_V area_F area_V integral.
exact: (@menne_6_3_ltwo_scalar_endpoint_patch R V F u f w interior_V (2*rho) v z mass M
  diam0 z0 v0 M0 open_V convex_V measured_F FV diameter LV LF Lf_V bounded f0 bound_V weak_V area_F area_V integral).
Qed.

End InterpolationWeakEndpointBall.
