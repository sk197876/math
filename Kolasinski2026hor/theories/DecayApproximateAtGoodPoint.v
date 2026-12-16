(** Kolasiński, Lemma 10.7, at one good point. The stationary
    varifold has been translated to the origin and the first-order
    candidate is given on the original carrier. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanRectangularAdjoint
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP Hom CoveringFamilyUP MetricClosedBalls MetricSubsetBackground
  EuclideanClosedBallCompact HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction MetricDensities
  PositiveRadiusLimits MeasureApproximateTangentUP PartialFunctionUP
  ExtendedRealBounds RealPower RealPowerNaturalHausdorff.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement AllardLocalWeightRegularity AllardMonotonicityLemma AllardMonotonicityDensity.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import Section8LemmaSetting Section8TiltMeasures DecayExcess DecaySupremum
  DecayIteration DecayJetCentered
  DecayApproximateContraction DecayApproximateDyadic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayApproximateAtGoodPoint.
Variables (R : realType) (d l Q k : nat).
Local Notation m := d.+1.
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation B t := (@metric_closed_ball R (X n) (0:X n) t).
Variables (U : set (X n)) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (A : set (X n)) (a : X n) (D : R).
Local Notation mu := (local_varifold_weight V).
Local Notation Theta := ([set x : X n | partial_function_graph (metric_density m mu) x (Q%:R:R)%:E]).
Local Notation tilt F := (mk2_squared_tilt T (allard_local_to_ambient V) F).
Local Notation A0 := ((fun z : X n => (z-a : X n)) @` A).
Local Notation contraction := (@mk2_10_7_decay_contraction R k).
Local Notation scale := ((2:R)^+10).

Theorem mk2_10_7_at_good_point (dim : (m <= n)%N) :
  (2 <= m)%N -> (0 < l)%N -> (0 < Q)%N -> (0 < k)%N ->
  0 < D -> B D `<=` U -> open U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n m U V U = 0%E ->
  mk2_8_2_projections T p q -> Theta 0 ->
  (forall v, measure_approximate_tangent_cone (GN n) mu m (0:X n) v ->
    (set_val T : Hom (E n) (E n)) v=v) ->
  positive_radius_upper_limit (fun s => (tilt (B s)/(s^+m)%:E)%E) = 0%E ->
  (forall e, 0 < e -> exists t, 0 < t /\ forall s, 0 < s < t -> (mu (B s `\` Theta) <= (e*s^+m)%:E)%E) ->
  measure_measurable H A -> (forall E, (H (A0 `&` E) <= mu E)%E) ->
  (upper_metric_density m (measure_restrict H A) a < +oo)%E ->
  (exists P1, @santilli_3_8_candidate R n m T dim A a 1 0 P1) ->
  forall alpha, 0 < alpha < 1 -> exists F, @santilli_3_8_candidate R n m T dim A a k alpha F.
Proof.
move=> dim_m codim Q0 k0 D0 D_U open_U integral_V stationary_V frame
  density tangent tilt_limit density_error measured_A dominates upper_density first alpha alpha_range.
have [contraction_range [_ exponent]] := @mk2_10_7_decay_contraction_exponent R k.
have J2 : (2 <= k.+2)%N by rewrite !ltnS leq0n.
have [r [r0 [r1 [Gamma [f [v [chi
  [r00 [r_eq [r_range [range1 [Gamma1 [cutoff [smooth [decays [slopes [adjacent _]]]]]]]]]]]]]]]]] :=
  @mk2_10_5_with_comparison_geometry R d l Q k.+2 U V T p q contraction D
    dim_m codim Q0 J2 contraction_range D0 D_U open_U integral_V stationary_V frame density tangent tilt_limit density_error.
have [C [C0 decays_at]] := decays.
have [L [L0 geometry]] := slopes.
pose rstar := Num.min D (r1/2).
have r10 := (andP range1).1.
have rr : 0 < rstar by rewrite /rstar lt_min D0 divr_gt0 ?ltr0n.
have rstar_D : rstar <= D by rewrite /rstar ge_min lexx.
have rstar_r1 : rstar < r1.
  have le_half : rstar <= r1/2 by rewrite /rstar ge_min lexx orbT.
  apply: le_lt_trans le_half _.
  by rewrite ltr_pdivrMr ?ltr0n // -[ltLHS]mulr1 ltr_pM2l ?ltr1n.
have scale0 : 0 < scale by rewrite exprn_gt0 ?ltr0n.
have r1_cap : r1 <= r/scale by apply: le_trans (andP range1).2 _; rewrite ge_min lexx orbT.
have rp : scale*r1 <= r by move: r1_cap; rewrite ler_pdivlMr ?scale0 // mulrC.
have scaled_small t : 0 < t <= rstar -> 0 < scale*t < r.
  move=> /andP[t0 t_r].
  have less := le_lt_trans t_r rstar_r1.
  have below : scale*t < scale*r1 by rewrite ltr_pM2l.
  by rewrite mulr_gt0 // (lt_le_trans below rp).
have scaled_mono t : 0 <= t -> t <= scale*t.
  move=> t0.
  have one_two : (1:R) <= 2 by rewrite ler1n.
  have two_scale : (2:R) <= scale by rewrite -[leLHS]expr1 ler_weXn2l ?ler1n.
  by have bound := @ler_wpM2r R t t0 1 scale (le_trans one_two two_scale); rewrite mul1r in bound.
have original_small t : 0 < t <= rstar -> 0 < t < r.
  move=> /[dup] near /andP[t0 _].
  by rewrite t0 (le_lt_trans (scaled_mono t (ltW t0)) (andP (scaled_small t near)).2).
have rstar1 := le_trans (ltW (andP (original_small rstar (andb_true_intro (conj rr (lexx _))))).2) (andP r_range).2.
have radius : 0 < rstar <= 1 by rewrite rr rstar1.
pose graph t := ((fun x : X m =>
  (euclidean_rectangular_adjoint p x+euclidean_rectangular_adjoint q (f t x) : X n)) @` setT).
pose zeta := @mk2_9_25_decay_supremum R (fun s => fine (@mk2_9_8_beta R m l U T (0:X n) s V (graph s))).
apply: (@mk2_10_7_dyadic_comparisons R m l k U V T p q A a (fun t => v (32*t)) f zeta
  rstar L C Gamma dim (leq_trans (ltn0Sn 1) dim_m) k0 open_U integral_V.1 frame radius
  (And3 L0 C0 (le_trans ler01 Gamma1)) measured_A dominates upper_density first _ _ _ alpha alpha_range).
- move=> t /[dup] near /andP[t0 tD].
  have t_U : B t `<=` U.
    move=> x close_x; apply: D_U.
    exact: le_trans close_x (le_trans tD rstar_D).
  have mass : (mu (B t) < +oo)%E.
    apply: (allard_local_weight_compact_finite open_U integral_V.1 _
      (@euclidean_closed_metric_ball_compact R n 0 t) t_U).
    move=> F _ F_U.
    by rewrite (allard_stationary_local_zero integral_V.1 stationary_V F_U) ltey.
  have at_t := original_small t near.
  have [_ [_ [fin regular]]] := smooth t at_t.
  have [geom [beta_le slope]] := geometry t at_t.
  have weight := (andP (decays_at t at_t)).2.
  rewrite exponent (@real_power_natural_exponent R t k.+2 (ltW t0)) in weight.
  by split=> //; split=> //; split=> //; split=> //; split=> //; split; [exact: le_trans beta_le weight|].
- move=> t near.
  have bound := (andP (decays_at _ (scaled_small t near))).2.
  rewrite exponent in bound.
  exact bound.
move=> t t' h x /andP[t0 near] range' top Bx.
have within : 0 < t < r1 by rewrite t0 (le_lt_trans near rstar_r1).
exact: adjacent t t' h x within range' (leq_trans top (leqnSn _)) Bx.
Qed.

End DecayApproximateAtGoodPoint.
