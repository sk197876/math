(** Kolasiński, Lemma 10.5, equation (diff-sup).
    Restrict the Poincaré estimate to the closed half-ball.
    Its normalised volume gives the mean-square witness, and
    the first differential bounds the oscillation on that ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanLebesgueBoxes EuclideanBallVolume EuclideanClosedBallVolume InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormDifferentialUP NormDifferentialConvexBound Hom
  InnerConvex InnerClosedBallConvex CoveringFamilyUP MetricClosedBalls TopologicalBorel MeasureUP MeasureRestriction
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP ExtendedPositivePower FiniteLpLowerLimitFiniteness
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP RealPower RealPowerNaturalHausdorff.
From GT2001 Require Import MollificationLpRestriction.
From MK2 Require Import DecayJetValueEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetValueAtScale.
Variables (R : realType) (m k : nat) (s : R) (u : R_n R m -> R_n R k).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R k).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation U := (@metric_open_ball R [the metricType R of T] (0%R:T) (32*s)).
Local Notation B := (@metric_closed_ball R [the metricType R of T] (0%R:T) (s/2)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu := (measure_restrict Leb U).
Local Notation nu := (measure_restrict Leb B).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Local Notation measure_nu := (measure_restrict_is_measure measure_Leb B).
Local Notation val := (fun x : T => NY (u x)).
Local Notation L mu := (total_scalar_lp mu (2:R)%:E val).
Local Notation N mu := (finite_total_scalar_lp_norm mu (2:R)%:E val).
Local Notation base_volume := (euclidean_unit_ball_volume R m*((2:R)^-1)^+m).

Theorem mk2_10_5_value_at_scale (C G zeta : R) (D : X -> Hom X Y) :
  0 < s -> 0 <= C -> 0 <= G -> 0 <= zeta -> L mu ->
  N mu <= C*s*Num.sqrt (s^+m)*zeta ->
  (forall x, B x -> has_norm_differential NX NY U u x (D x)) ->
  (forall x h, B x -> NY (D x h) <= (G*zeta)*NX h) ->
  forall x, B x -> NY (u x) <= (C/Num.sqrt base_volume+G)*s*zeta.
Proof.
move=> s0 C0 G0 zeta0 lp large derivative op_bound.
have half0 : 0 < s/2 by rewrite divr_gt0 ?ltr0n.
have inside : B `<=` U.
  move=> x hx; apply: le_lt_trans hx _.
  rewrite ltr_pdivrMr ?ltr0n //.
  have e : (32:R)*s*2=64*s by ring.
  by rewrite e -[ltLHS]mul1r ltr_pM2r ?ltr1n.
have measured_B : measure_measurable Leb B.
  apply: (@euclidean_borel_measurable R m B); apply: (@closed_borel_set T B).
  exact: (@metric_closed_ball_closed R [the metricType R of T] (0%R:T) (s/2)).
have restricted : measure_restrict mu B = nu.
  apply: funext=> E; rewrite /measure_restrict setIA.
  have -> : U `&` B=B by apply/seteqP; split=> x; [by move=> []|move=> Bx; split=> //; exact: inside].
  by [].
have [lp_small bound] := @gt_7_2_restriction_lp_bound R T mu measure_mu 2 (ler1n R 2) B
  (measure_restrict_measurable U measured_B) val lp.
rewrite restricted in lp_small bound.
have norm0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws measure_nu (2:R)%:E) lp_small.
have integral := @nonnegative_total_lp_power_integral R T nu measure_nu 2 val lp_small
  (fun x => inner_norm_nonnegative JP (u x)).
rewrite (@real_power_natural_exponent R (N nu) 2 norm0) in integral.
have square : is_measure_integral nu (real_total_integrand (fun x => (val x)^+2)) ((N nu)^+2)%:E.
  apply: (measure_integral_graph_equivalent _ integral)=> x y.
  rewrite real_total_integrand_graph.
  change ((real_power (val x) 2)%:E=y <-> ((val x)^+2)%:E=y).
  by rewrite (@real_power_natural_exponent R (val x) 2 (inner_norm_nonnegative JP (u x))).
have product_volume : euclidean_unit_ball_volume R m*(s/2)^+m = base_volume*s^+m.
  by rewrite exprMn [s^+m*_]mulrC mulrA.
have volume : nu setT = (base_volume*s^+m)%:E.
  by rewrite /measure_restrict setIT euclidean_closed_ball_normalized_volume ?product_volume ?ltW.
have base0 : 0 < base_volume.
  by apply: mulr_gt0 (euclidean_unit_ball_volumeE R m).2 _; rewrite exprn_gt0 ?invr_gt0 ?ltr0n.
have volume0 := mulr_gt0 base0 (exprn_gt0 m s0).
have root0 : 0 < Num.sqrt base_volume by rewrite sqrtr_gt0.
pose height := (C/Num.sqrt base_volume)*s*zeta.
have height0 : 0 <= height := mulr_ge0 (mulr_ge0 (divr_ge0 C0 (ltW root0)) (ltW s0)) zeta0.
have upper0 : 0 <= C*s*Num.sqrt (s^+m)*zeta :=
  mulr_ge0 (mulr_ge0 (mulr_ge0 C0 (ltW s0)) (sqrtr_ge0 _)) zeta0.
have square_bound : (N nu)^+2 <= height^+2*(base_volume*s^+m).
  have h := le_trans bound large.
  rewrite -(ler_sqr norm0 upper0) in h.
  apply: le_trans h _.
  have invroot : (Num.sqrt base_volume)^-1 ^+ 2 = base_volume^-1.
    by rewrite (exprVn (Num.sqrt base_volume) 2) (sqr_sqrtr (ltW base0)).
  have height_square : height^+2 = C^+2*(base_volume^-1)*s^+2*zeta^+2.
    by rewrite /height !exprMn invroot.
  have energy_square : (C*s*Num.sqrt (s^+m)*zeta)^+2 = C^+2*s^+2*s^+m*zeta^+2.
    by rewrite !exprMn sqr_sqrtr ?exprn_ge0 ?ltW.
  have eq : C^+2*(base_volume^-1)*s^+2*zeta^+2*(base_volume*s^+m) =
      (C^+2*s^+2*s^+m*zeta^+2)*(base_volume^-1*base_volume) by ring.
  by rewrite height_square energy_square eq mulVf ?(gt_eqF base0) ?mulr1.
have oscillation x y : B x -> B y -> NY (u x-u y) <= G*s*zeta.
  move=> Bx By.
  have lipschitz := @norm_differential_convex_bound R X Y NX NY (inner_norm_real_norm IP)
    (inner_norm_real_norm JP) U B u (G*zeta) (@inner_metric_closed_ball_convex R X _ IP 0 (s/2))
    (mulr_ge0 G0 zeta0) (fun x Bx => ex_intro _ (D x) (conj (derivative x Bx) (fun h => op_bound x h Bx))) x y Bx By.
  have radius x' : B x' -> NX x' <= s/2.
    by change (NX (0-x') <= s/2 -> NX x' <= s/2); rewrite sub0r inner_normN.
  have diam : NX (x-y) <= s.
    have tri := inner_norm_triangle IP x (-y).
    rewrite inner_normN in tri.
    have h := lerD (radius x Bx) (radius y By).
    have e : s/2+s/2=s by field.
    by rewrite e in h; exact: le_trans tri h.
  have e : G*zeta*s = G*s*zeta by ring.
  by rewrite -e; exact: le_trans lipschitz (@ler_wpM2l R (G*zeta) (mulr_ge0 G0 zeta0) _ _ diam).
have estimate := @mk2_10_5_value_bound_from_square_integral R T Leb B (base_volume*s^+m)
  Y NY (inner_norm_real_norm JP) u _ height (G*s*zeta) measure_Leb volume0 volume height0 square square_bound oscillation.
have e : height+G*s*zeta = (C/Num.sqrt base_volume+G)*s*zeta by rewrite /height; ring.
by rewrite e in estimate.
Qed.

End DecayJetValueAtScale.
