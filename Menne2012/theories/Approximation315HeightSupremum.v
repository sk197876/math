(** Menne (2010), final assertion of Lemma 3.15(6), pp. 390 and 398.
    For each point of H choose a nearby full base point at which the
    comparison height is bounded by its essential supremum. Let the
    excess in the radius of the inset ball tend to zero. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import EuclideanInnerProduct InnerMetric MetricClosedBalls
  CoveringFamilyUP EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureEssentialNorm MeasureEssentialNormAttainment ExtendedRealBounds RealPower
  PartialFunctionUP PartialFunctionBasic.
From Menne2012 Require Import Approximation315EssentialHeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightSupremum.
Variables (R : realType) (X : choiceType) (n : nat).
Local Notation Y0 := (inner_metric_space (@euclidean_inner_productP R n.+1)).
Local Notation L := (@euclidean_lebesgue_measure R n.+1).
Local Notation alpha := (euclidean_unit_ball_volume R n.+1).
Variable p : X -> Y0.
Variables (H : set X) (Y : set Y0) (a : Y0) (r lambda : R).
Variables (d : X -> R) (g : Y0 -> R).
Local Notation base := (metric_closed_ball a r).
Local Notation m := (L (base `\` Y)).
Local Notation rho := (real_power (fine m/alpha) (n.+1%:R)^-1).
Local Notation ess := (measure_essential_norm (measure_restrict L Y)
  (fun t : R => `|t|) (partial_function_total g)).

Theorem menne_3_15_height_supremum_of_near_estimate :
  0 < r -> 0 < lambda <= 1 -> measure_measurable L Y ->
  (m <= ((1/2)*alpha*(lambda/6*r)^+n.+1)%:E)%E ->
  (forall x, H x -> base (p x)) ->
  (forall x y, H x -> Y y -> mdist (p x) y <= lambda*r -> d x <= mdist (p x) y+g y) ->
  (extended_real_sup [set (d x)%:E | x in H] <= ess + (2*rho)%:E)%E.
Proof.
move=> r0 /andP [l0 l1] meas_Y small base_H near.
have hL := @euclidean_lebesgue_is_measure R n.+1.
have restricted := measure_restrict_is_measure hL Y.
have whole : measure_almost_everywhere (measure_restrict L Y) (partial_function_domain (partial_function_total g)).
  by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true restricted.
have essential := @measure_essential_norm_almost_bound R Y0 R (measure_restrict L Y) restricted
  (fun t => `|t|) (partial_function_total g) whole.
have ess0 := @measure_essential_norm_nonnegative R Y0 R (measure_restrict L Y)
  (fun t => `|t|) (partial_function_total g).
apply: extended_real_sup_least=> z [x Hx <-].
case essE: ess=> [K| |]; last by move: ess0; rewrite essE leeNy_eq.
- have essential_good : measure_almost_everywhere_on L Y [set y | g y <= K].
    apply: (measure_almost_everywhere_mono restricted _ essential).
    move=> y [v [gv bound]].
    change (g y = v) in gv.
    by move: bound; rewrite essE lee_fin -gv; apply: le_trans (ler_norm _).
  have u_range : 0 < lambda/6 <= 1.
    apply/andP; split; first by rewrite divr_gt0 ?ltr0n.
    rewrite ler_pdivrMr ?ltr0n // mul1r.
    by apply: le_trans l1 _; rewrite ler1n.
  rewrite -EFinD lee_fin.
  apply/ler_addgt0Pr=> delta delta0.
  have [y [Yy [gy [near_u near_rho]]]] :=
    @menne_3_15_near_essential_point R n a r (lambda/6) Y [set y | g y <= K]
      r0 u_range meas_Y small essential_good (p x) (base_H x Hx) delta delta0.
  have factor : 2*(lambda/6*r) <= lambda*r.
    have lt_six : 2*(lambda/6) <= lambda.
      move: l0; rewrite mulrA [(2:R)*lambda]mulrC -mulrA.
      have h : (2:R)/6 <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler_nat.
      by move=> pos; apply: (le_trans (ler_wpM2l (ltW pos) h)); rewrite mulr1.
    by rewrite mulrA; exact: (ler_wpM2r (ltW r0) lt_six).
  have estimate := @near x y Hx Yy (le_trans near_u factor).
  apply: le_trans estimate (le_trans (lerD near_rho gy) _).
  by rewrite [in leLHS]addrC addrA.
- by rewrite addye // leey.
Qed.

End HeightSupremum.
